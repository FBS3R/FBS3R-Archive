# Hopf–Bell Lean 4 verification

Formalization of selected mathematical claims in the confirmed TeX revision (2).
See **VERIFICATION_REPORT.md** for what was built, and **TRACEABILITY.md**
and **claims.json** for the source-to-proof map. See **INDEPENDENT_REVIEW.md**
for the independent mathematical review and convention cautions.

## Replay

Install [elan](https://lean-lang.org/install/) or put Lean 4.19.0 and Lake
on PATH. Dependencies are locked in `lake-manifest.json`.

```sh
export XDG_CACHE_HOME="$PWD/.cache"
lake exe cache get
lake build
python3 audit.py
lake env lean Audit.lean
```

The cache supplies compiled **dependencies**, not compiled proofs from this
project. The project's Lean files are rebuilt from sources by `lake build`.
For a clean local replay while retaining the downloaded dependency cache,
remove only the project-local `.lake/build` before rebuilding. `build.log`
records the run and `axiom_audit.txt` records the resulting dependency checks.
The archive includes no prebuilt project proofs.
