from datetime import datetime
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest

from export_proofs import export, PIN_FILES


PROOF = b"import Mathlib\n\ntheorem witness : True := trivial\n"
START = "2026-11-24T12:00:00+00:00"
LATER = "2026-11-24T12:00:01+00:00"
EPOCH = datetime.fromisoformat(LATER)
MODEL = "fixture model"
RUN = "fixture run"
PROOFWIKI = {
    "source": 'ProofWiki, "True: /- delimiter -/"',
    "url": "https://proofwiki.org/wiki/True",
    "license": "CC-BY-SA-4.0",
}
STACKS = {
    "source": "Stacks Project, Tag 0000",
    "url": "https://stacks.math.columbia.edu/tag/0000",
    "license": "GFDL-1.2",
}
ARXIV = {
    "title": "Fixture theorem",
    "authors": ["A. Author", "B. Author"],
    "arxiv": "1234.12345v1",
    "url": "https://arxiv.org/abs/1234.12345v1",
    "license": "CC-BY-4.0",
}
THOUSAND = {
    "source": "1000+ Theorems, Fixture theorem",
    "url": "https://1000-plus.github.io/",
    "license": "Public domain",
}


class ExportTests(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.store = self.root / "store"
        self.checker = self.root / "checker"
        self.output = self.root / "formalized"
        self.checker.mkdir()
        self.git("init", "-q")
        for name in PIN_FILES:
            (self.checker / name).write_text(f"fixture {name}\n")
        self.git("add", *PIN_FILES)
        self.git("-c", "user.name=Fixture", "-c", "user.email=fixture@example.org", "commit", "-qm", "Pin checker.")
        self.base = self.git("rev-parse", "HEAD").strip()
        for family in ("arxiv", "thousand-plus"):
            directory = self.output / family
            directory.mkdir(parents=True)
            (directory / "LICENSE").write_text("License index\n")

    def git(self, *args):
        return subprocess.check_output(["git", "-C", str(self.checker), *args], text=True)

    def record(self, ident, citation=PROOFWIKI, stored_at=START, **overrides):
        receipt = {
            "source_file": f"/input/packets/{ident}/check.json",
            "track": "formalization",
            "kim_fence": False,
            "citation_incomplete": False,
            "checker": {"command": ["lake", "env", "lean", "fixture.lean"], "exit": 0},
            "axioms": ["propext"],
            "model": MODEL,
            "run_id": RUN,
            "source_citation": citation,
            "source_license": citation["license"],
            "proof_sha256": sha256(PROOF).hexdigest(),
            "stored_at": stored_at,
            "base_sha": self.base,
            **overrides,
        }
        path = self.store / "proofs" / ident / "attempt.json"
        path.parent.mkdir(parents=True)
        path.write_text(json.dumps(receipt))
        path.with_suffix(".lean").write_bytes(PROOF)
        return path.relative_to(self.store).as_posix()

    def test_receipts_order_and_resuming_at_a_tied_timestamp(self):
        self.record("03", STACKS, LATER)
        self.record("02", PROOFWIKI, LATER)
        self.record("01", PROOFWIKI)
        first = export(self.store, self.checker, self.output, None, 2)
        self.assertEqual([row["module"].split("/")[0] for row in first["selected"]], ["proofwiki"] * 2)
        self.assertEqual(first["exclusions"], {"batch-limit": 1})
        module = self.output / first["selected"][0]["module"]
        lean = module.read_text()
        self.assertTrue(lean.startswith("module\n\npublic import Mathlib\n\n/-!\n"))
        self.assertIn("public section\n\n", lean)
        citation = lean.splitlines()[5].removeprefix("Source citation: ")
        self.assertEqual(json.loads(citation), PROOFWIKI)
        self.assertIn(f"Model: {MODEL}\nRun ID: {RUN}\nChecker receipt: ", lean)
        self.assertTrue(lean.endswith(PROOF.decode().splitlines()[-1] + "\n"))
        self.assertEqual(self.base, self.git("rev-parse", "HEAD").strip())
        for name in PIN_FILES:
            self.assertEqual((self.output / name).read_bytes(), (self.checker / name).read_bytes())
        self.assertEqual(export(self.store, self.checker, self.output, None, 2, verify=True), first)
        second = export(self.store, self.checker, self.output, EPOCH, 2)
        self.assertEqual(second["sources_exported"], {"stacks": 1})
        self.assertEqual(second["exclusions"], {"already-exported": 1, "before-since": 1})

    def test_one_exclusion_per_unselected_record(self):
        excluded = {
            self.record("pb1122h-roadmap"): "tau-ceti-roadmap",
            self.record("pb1123r-roadmap"): "tau-ceti-roadmap",
            self.record("grh-batch"): "tau-ceti-roadmap",
            self.record("miniF2F-1"): "benchmark",
            self.record("PutnamBench-1"): "benchmark",
            self.record("ProofNet-1"): "benchmark",
            self.record("formal-conjectures-1"): "formal-conjectures",
            self.record("paper-a-1"): "paper-a-b-c",
            self.record("paper_b-1"): "paper-a-b-c",
            self.record("PaperC-1"): "paper-a-b-c",
            self.record("no-track", track=None): "track-not-formalization",
            self.record("fenced", kim_fence=True): "kim-fence",
            self.record("uncited", citation_incomplete=True): "citation-incomplete",
            self.record("failed-check", checker={"command": ["lean"], "exit": 1}): "checker-receipt",
            self.record("bad-axiom", axioms=["sorryAx"]): "axioms",
            self.record("bad-license", source_license="Apache-2.0"): "source-license-conflict",
            self.record("bad-hash", proof_sha256="0"): "proof-missing-or-hash-mismatch",
            self.record("arxiv-unlicensed", {**ARXIV, "license": "arXiv nonexclusive"}): "arxiv-redistribution-terms",
        }
        self.record("eligible")
        report = export(self.store, self.checker, self.output, None, 500)
        self.assertEqual(dict(report["excluded_records"]), excluded)
        self.assertEqual(report["records"], len(excluded) + 1)
        self.assertEqual(report["licenses_exported"], {"CC-BY-SA-4.0": 1})

    def test_per_source_terms_and_verification(self):
        self.record("arxiv", ARXIV)
        self.record("thousand-plus", THOUSAND)
        report = export(self.store, self.checker, self.output, None, 500)
        self.assertEqual(report["sources_exported"], {"arxiv": 1, "thousand-plus": 1})
        for row, citation in zip(report["selected"], [ARXIV, THOUSAND], strict=True):
            source = self.output / row["module"]
            self.assertIn(json.dumps(citation, sort_keys=True), source.read_text())
            self.assertIn(citation["license"], (source.parent / "LICENSE").read_text())
        self.assertEqual(export(self.store, self.checker, self.output, None, 500, verify=True), report)
        (self.output / report["selected"][0]["module"]).write_text("drift\n")
        with self.assertRaisesRegex(ValueError, "export differs"):
            export(self.store, self.checker, self.output, None, 500, verify=True)

    def test_pin_mismatch_is_rejected_before_writing_modules(self):
        self.record("proof")
        (self.output / "lean-toolchain").write_text("another toolchain\n")
        with self.assertRaisesRegex(ValueError, "differs from the checker pin"):
            export(self.store, self.checker, self.output, None, 500)
        self.assertFalse(any(self.output.rglob("*.lean")))

    def test_documented_audit_selects_modules_from_every_populated_source_family(self):
        readme = Path(__file__).with_name("README.md").read_text()
        audit_section = readme.split("## Check the collection", 1)[1]
        commands = audit_section.split("```sh\n", 1)[1].split("\n```", 1)[0]
        mock_lake = """lake() {
    if [ "$1" != build ]; then printf '%s\\n' "$@"; fi
}
"""
        expected = ["env", "lean", "--run", "Audit.lean"]
        for families in (("proofwiki", "stacks"), ("arxiv", "thousand-plus")):
            for family in families:
                module = self.output / family / "example.lean"
                module.parent.mkdir(exist_ok=True)
                module.touch()
                expected.append(module.relative_to(self.output).as_posix())
            with self.subTest(populated=len(expected) - 4):
                result = subprocess.run(
                    ["sh", "-ec", mock_lake + commands],
                    cwd=self.output, check=True, capture_output=True, text=True,
                )
                self.assertEqual(result.stdout.splitlines(), expected)


if __name__ == "__main__":
    unittest.main()
