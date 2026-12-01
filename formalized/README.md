# Public proof exports

Each Lean module records the published theorem it formalizes, the generating
model, the run ID and the proof-store checker receipt. Source-family directories
carry the applicable license terms.

- [ProofWiki](proofwiki/)
- [Stacks Project](stacks/)
- [arXiv](arxiv/)
- [1000+ Theorems](thousand-plus/)

## Check the collection

Run from this directory. Use the pinned Lean toolchain and Mathlib revision
in `lean-toolchain` and `lake-manifest.json`.

```sh
lake build && (
    set --
    for proof in proofwiki/*.lean stacks/*.lean arxiv/*.lean thousand-plus/*.lean; do
        if [ -f "$proof" ]; then
            set -- "$@" "$proof"
        fi
    done
    lake env lean --run Audit.lean "$@"
)
```

Pass every exported Lean file to the audit. The audit reads the compiled
declarations, including private helpers, and checks their transitive axiom
dependencies. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Daily export

The exporter needs a proof-store checkout and a Git repository containing
the records' checker base commits. The first batch uses checker base
`b608709b45f23ccda55703d572b0adb1fdec30fd`.

```sh
python3 export_proofs.py --store /path/to/proof-store --checker-repo /path/to/checker-repo \
  --since 2026-11-24T17:00:46+00:00 --report /path/to/export-report.json
python3 -B -m unittest discover -p 'test_*.py'
```

Use the latest exported `stored_at` as the cursor. The lower bound is inclusive
so that a batch boundary can split records with the same timestamp. The
exporter skips existing modules and adds at most 500 per run, ordered by
timestamp then record path. The exporter never exports a module listed in
`EXCLUDED-FIDELITY.txt`. To compare the surviving initial batch against existing
modules and pins, use `--verify --limit 460` without a cursor. The report
lists each excluded receipt and its primary reason. Build and audit the
updated collection before publishing it.
