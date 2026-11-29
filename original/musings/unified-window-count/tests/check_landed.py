"""Check the one-base corollary against the exact sources in the landed bundle."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile


def main():
    project = Path(__file__).resolve().parents[1]
    lock = json.loads(project.with_suffix(".lock.json").read_text())
    bundle = project.parent / "onebase-count" / "submit.bundle"
    assert hashlib.sha256(bundle.read_bytes()).hexdigest() == lock["onebase_bundle_sha256"]
    commit = lock["onebase_commit"]

    with tempfile.TemporaryDirectory(prefix="landed-", dir=project / ".lake") as directory:
        stage = Path(directory)
        subprocess.run(["git", "init", "-q", str(stage)], check=True)
        subprocess.run(["git", "-C", str(stage), "fetch", "-q", "--no-tags", str(bundle), commit],
                       check=True)
        (stage / "OneBase").mkdir()

        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(stage), os.environ["LEAN_PATH"]]))
        for module in ("Model", "Correctness", "Bounds"):
            source = stage / "OneBase" / f"{module}.lean"
            with source.open("wb") as output:
                subprocess.run(["git", "-C", str(stage), "show", f"{commit}:OneBase/{module}.lean"],
                               stdout=output, check=True)
            subprocess.run(["lean", "-j1", f"--root={stage}", "-o", str(source.with_suffix(".olean")),
                            str(source)], cwd=project, env=env, check=True)
        print(f"Checking the frontier and counting corollaries against landed commit {commit}.",
              flush=True)
        subprocess.run(["lean", "-j1", "tests/LandedOneBase.lean"], cwd=project, env=env, check=True)


if __name__ == "__main__":
    main()
