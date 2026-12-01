#!/usr/bin/env python3
"""Export dated, checked proof-store records to a public Lake project."""

import argparse
from collections import Counter
from dataclasses import dataclass
from datetime import datetime, timezone
import fcntl
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import NamedTemporaryFile
from urllib.parse import urlsplit


AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FAMILIES = {
    "proofwiki.org": "proofwiki",
    "stacks.math.columbia.edu": "stacks",
    "arxiv.org": "arxiv",
    "1000-plus.github.io": "thousand-plus",
}
# Explicit redistribution terms supported by the per-source license index.
PAPER_TERMS = {
    "CC0-1.0": "https://creativecommons.org/publicdomain/zero/1.0/",
    **{
        f"CC-{kind}-{version}": f"https://creativecommons.org/licenses/{kind.lower()}/{version}/"
        for kind in ("BY", "BY-SA", "BY-NC", "BY-NC-SA")
        for version in ("3.0", "4.0")
    },
}
THOUSAND_PLUS_TERMS = {"Public domain": "https://1000-plus.github.io/", **PAPER_TERMS}
PIN_FILES = ("lean-toolchain", "lake-manifest.json")


def timestamp(value):
    parsed = datetime.fromisoformat(value)
    if parsed.utcoffset() is None:
        raise ValueError(f"stored_at needs a timezone: {value}")
    return parsed


def json_text(value):
    return json.dumps(value, ensure_ascii=False, sort_keys=True)


@dataclass
class Record:
    path: Path
    data: dict

    @property
    def citation(self):
        citation = self.data.get("source_citation")
        return citation if isinstance(citation, dict) else {}

    @property
    def packet(self):
        source_file = Path(self.data.get("source_file", ""))
        return source_file.parent.name if source_file.name == "check.json" else source_file.stem

    @property
    def family(self):
        url = self.citation.get("url", self.citation.get("reference"))
        if isinstance(url, str):
            parsed = urlsplit(url)
            if parsed.scheme in ("https", "http") and parsed.hostname:
                return FAMILIES.get(parsed.hostname.removeprefix("www."))

    @property
    def license(self):
        return self.citation.get("license")

    @property
    def module(self):
        packet = re.sub(r"[^a-zA-Z0-9_]+", "_", self.packet)[:100].rstrip("_")
        return Path(self.family) / f"P_{packet}_{self.path.stem}.lean"


def exclusion(record):
    data = record.data
    citation = record.citation
    origin = " ".join(
        str(data.get(field, "") or "") for field in
        ("source_file", "run_id", "census_id", "source", "tier")
    ) + " " + json_text(data.get("source_citation"))
    if re.search(r"\b(?:miniF2F|PutnamBench|ProofNet)\b|\b(?:mf|pbn|pnet)\d+-", origin, re.I):
        return "benchmark"
    if re.search(r"formal[-_ ]conjectures|\bfc\d+t-", origin, re.I):
        return "formal-conjectures"
    if re.search(r"\bpaper[ _-]?[ABC]\b", origin, re.I):
        return "paper-a-b-c"
    if re.search(r"\b(?:pb1122h|pb1123r)-|Tau[ _-]?Ceti|\bgrh(?:\d|\b)|\btc-",
                 origin, re.I):
        return "tau-ceti-roadmap"
    if data.get("track") != "formalization":
        return "track-not-formalization"
    if data.get("kim_fence") is not False:
        return "kim-fence"
    if data.get("citation_incomplete") is not False:
        return "citation-incomplete"
    checker = data.get("checker")
    if (not isinstance(checker, dict) or type(checker.get("exit")) is not int
            or checker["exit"] != 0 or not checker.get("command")):
        return "checker-receipt"
    axioms = data.get("axioms")
    if not isinstance(axioms, list) or any(not isinstance(a, str) or a not in AXIOMS for a in axioms):
        return "axioms"
    if record.family is None:
        return "unsupported-source"
    if not any(citation.get(field) for field in ("source", "title", "tag")):
        return "citation-incomplete"
    if record.family == "arxiv":
        if record.license not in PAPER_TERMS:
            return "arxiv-redistribution-terms"
        # Legacy source strings supply title, authors and identifier in one field.
        combined = citation.get("source", "")
        if not (citation.get("title") and citation.get("authors") and citation.get("arxiv")
                or re.search(r'^arXiv:\S+,\s+"[^"]+",\s+by\s+\S', combined)):
            return "citation-incomplete"
    if record.family == "thousand-plus" and record.license not in THOUSAND_PLUS_TERMS:
        return "thousand-plus-redistribution-terms"
    if (data.get("source_license") != record.license
            or record.family == "proofwiki" and record.license != "CC-BY-SA-4.0"
            or record.family == "stacks" and record.license != "GFDL-1.2"):
        return "source-license-conflict"
    if not all(data.get(field) for field in ("base_sha", "model", "run_id", "stored_at")):
        return "checker-receipt"
    return None


def render(record, proof):
    data = record.data
    receipt = {
        "axioms": data["axioms"],
        "base_sha": data["base_sha"],
        "checker": data["checker"],
        "proof_sha256": data["proof_sha256"],
        "stored_at": data["stored_at"],
    }
    citation = record.citation
    # JSON preserves bibliographic field values, including multiline citations.
    source = json_text(citation)
    body = "\n".join(line.rstrip(" \t") for line in proof.decode().splitlines()).rstrip("\n")
    # The store's standard Mathlib header predates the module system. Restrict
    # imports to the public Mathlib environment and keep the proof importable.
    modernized = body.startswith("import Mathlib\n\n")
    if modernized:
        body = body.removeprefix("import Mathlib")
        body = "module\n\npublic import Mathlib" + body
    # Keep a leading `module` or `prelude` in its original position. A module
    # docstring is a command, so place it after the initial import block.
    imports = list(re.finditer(r"^(?:(?:public|meta) )*import .+$", body, re.M))
    at = imports[-1].end() if imports else 0
    if not imports:
        header = re.match(r"(?:module\n+)?(?:prelude\n+)?", body)
        at = header.end()
    # Escape the Lean comment delimiters even when they occur within JSON strings.
    metadata = "\n".join((
        f"Source citation: {source}",
        f"Model: {data['model']}",
        f"Run ID: {data['run_id']}",
        f"Checker receipt: {json_text(receipt)}",
    )).replace("/-", "/\\u002d").replace("-/", "-\\u002f")
    docstring = f"/-!\n{metadata}\n-/\n\n"
    prefix = body[:at].rstrip()
    preamble = prefix + "\n\n" if prefix else ""
    public_section = "public section\n\n" if modernized else ""
    return preamble + docstring + public_section + body[at:].lstrip("\n") + "\n"


def required_pins(checker_repo, bases):
    pins = {}
    for base in sorted(bases):
        if not re.fullmatch(r"[0-9a-f]{40}", base):
            raise ValueError(f"invalid checker base: {base}")
        for name in PIN_FILES:
            content = subprocess.check_output(["git", "-C", str(checker_repo), "show", f"{base}:{name}"])
            if pins.setdefault(name, content) != content:
                raise ValueError(f"checker environments disagree on {name}; export them separately")
    return pins


def write_atomic(dest, content):
    dest.parent.mkdir(parents=True, exist_ok=True)
    with NamedTemporaryFile(dir=dest.parent, prefix=f".{dest.name}.", delete=False) as stream:
        path = Path(stream.name)
        try:
            stream.write(content)
            stream.close()
            path.chmod(0o644)
            path.replace(dest)
        finally:
            path.unlink(missing_ok=True)


def fidelity_exclusions(output):
    exclude_file = output / "EXCLUDED-FIDELITY.txt"
    try:
        lines = exclude_file.read_text(encoding="utf-8").splitlines()
    except FileNotFoundError:
        return set()

    families = "|".join(FAMILIES.values())
    modules = set()
    for number, line in enumerate(lines, 1):
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        if not re.fullmatch(rf"(?:{families})/P_[A-Za-z0-9_]+\.lean", line):
            raise ValueError(f"{exclude_file}:{number}: invalid module path: {line}")
        module = Path(line)
        dest = output / module
        if dest.exists() or dest.is_symlink():
            raise ValueError(f"fidelity-rejected module already exists: {dest}")
        modules.add(module)
    return modules


def export(store, checker_repo, output, since, limit, verify=False):
    # Serialize publication so two runs cannot race on the shared license indexes.
    if not verify:
        output.mkdir(parents=True, exist_ok=True)
    descriptor = os.open(output, os.O_RDONLY | os.O_DIRECTORY)
    try:
        fcntl.flock(descriptor, fcntl.LOCK_SH if verify else fcntl.LOCK_EX)
        return select_batch(store, checker_repo, output, since, limit, verify)
    finally:
        os.close(descriptor)


def select_batch(store, checker_repo, output, since, limit, verify):
    fidelity_rejected = fidelity_exclusions(output)
    counts = Counter()
    tracks = Counter()
    excluded = Counter()
    sources = Counter()
    licenses = Counter()
    selected = []
    ledger = []
    terms = {"arxiv": set(), "thousand-plus": set()}
    records = []
    for path in (store / "proofs").rglob("*.json"):
        try:
            data = json.loads(path.read_text(encoding="utf-8"))
            if not isinstance(data, dict):
                raise ValueError("expected a record object")
        except ValueError:
            data = {}
        record = Record(path.relative_to(store), data)
        records.append(record)
    if not records:
        raise ValueError(f"no proof-store records under {store / 'proofs'}")

    def order(record):
        try:
            return timestamp(record.data["stored_at"]), record.path.as_posix()
        except (KeyError, ValueError, TypeError):
            return datetime.max.replace(tzinfo=timezone.utc), record.path.as_posix()

    for record in sorted(records, key=order):
        data = record.data
        tracks[data.get("track") or "(unset)"] += 1
        reason = exclusion(record) if data else "invalid-record"
        if reason is None and record.module in fidelity_rejected:
            reason = "fidelity-rejected"
        if reason is None:
            try:
                stored_at = timestamp(data["stored_at"])
            except (ValueError, TypeError):
                reason = "invalid-stored-at"
        if reason is None and since is not None and stored_at < since:
            reason = "before-since"
        if reason is None and not verify and (output / record.module).exists():
            reason = "already-exported"
        if reason is None and len(selected) == limit:
            reason = "batch-limit"
        if reason is None:
            proof_path = store / record.path.with_suffix(".lean")
            proof = proof_path.read_bytes() if proof_path.is_file() else None
            if proof is None or sha256(proof).hexdigest() != data.get("proof_sha256"):
                reason = "proof-missing-or-hash-mismatch"
        if reason:
            excluded[reason] += 1
            ledger.append([record.path.as_posix(), reason])
            continue
        selected.append((record, render(record, proof)))
        sources[record.family] += 1
        licenses[record.license] += 1
        counts[data["track"]] += 1
        if record.family in terms:
            terms[record.family].add((str(record.module.name), record.license))

    files = {}
    for record, content in selected:
        if record.module in files:
            raise ValueError(f"module path collision: {record.module}")
        files[record.module] = content.encode()
    files.update({Path(name): content for name, content in required_pins(
        checker_repo, {record.data["base_sha"] for record, _ in selected}
    ).items()})
    for family, additions in terms.items():
        path = Path(family) / "LICENSE"
        if not additions:
            continue
        known_terms = PAPER_TERMS if family == "arxiv" else THOUSAND_PLUS_TERMS
        index = output / path
        text = index.read_text(encoding="utf-8")
        if verify:
            for module, license_id in additions:
                line = f"{module}\t{license_id}\t{known_terms[license_id]}"
                if line not in text.splitlines():
                    raise ValueError(f"missing license index entry: {line}")
        else:
            new_lines = {f"{name}\t{license_id}\t{known_terms[license_id]}" for name, license_id in additions}
            extra = sorted(new_lines.difference(text.splitlines()))
            if extra:
                files[path] = (text.rstrip() + "\n" + "\n".join(extra) + "\n").encode()

    for path, content in files.items():
        dest = output / path
        if verify and (not dest.is_file() or dest.read_bytes() != content):
            raise ValueError(f"export differs from the source record: {path}")
        if not verify and path.name in PIN_FILES and dest.exists() and dest.read_bytes() != content:
            raise ValueError(f"{path} differs from the checker pin; use a matching project")
    if not verify:
        # Publish pins and terms before making any proof visible. Completed
        # module writes survive an interrupted run and are skipped on retry.
        for path in sorted(files, key=lambda path: path.suffix == ".lean"):
            dest = output / path
            content = files[path]
            if not dest.exists() or dest.read_bytes() != content:
                write_atomic(dest, content)

    return {
        "records": len(records),
        "tracks_in_store": dict(tracks),
        "tracks_exported": dict(counts),
        "sources_exported": dict(sources),
        "licenses_exported": dict(licenses),
        "exclusions": dict(excluded),
        "excluded_records": ledger,
        "selected": [
            {
                "module": record.module.as_posix(),
                "record": record.path.as_posix(),
                "stored_at": record.data["stored_at"],
            }
            for record, _ in selected
        ],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--store", type=Path, required=True, help="proof-store checkout")
    parser.add_argument("--checker-repo", type=Path, required=True, help="Git repository with checker bases")
    parser.add_argument("--out", type=Path, default=Path(__file__).resolve().parent, help="Lake project")
    parser.add_argument("--since", type=timestamp, help="inclusive stored_at lower bound")
    parser.add_argument("--limit", type=int, default=500)
    parser.add_argument("--report", type=Path, help="write detailed JSON inventory")
    parser.add_argument("--verify", action="store_true", help="compare the selected batch against existing files")
    args = parser.parse_args()
    if not 1 <= args.limit <= 500:
        parser.error("--limit must be between 1 and 500")
    try:
        result = export(args.store, args.checker_repo, args.out, args.since, args.limit, args.verify)
    except (ValueError, OSError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"{error}\n")
    if args.report:
        with args.report.open("w", encoding="utf-8") as stream:
            json.dump(result, stream, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
            stream.write("\n")
    print(json_text({key: value for key, value in result.items() if key != "excluded_records" and key != "selected"}))


if __name__ == "__main__":
    main()
