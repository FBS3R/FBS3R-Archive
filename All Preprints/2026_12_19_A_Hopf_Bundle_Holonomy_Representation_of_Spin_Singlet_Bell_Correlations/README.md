# Hopf-Bundle Holonomy Representation of Spin-Singlet Bell Correlations
Andrei Preece and Boris Batenin — December 2026 revised preprint

## Release contents
- Revised manuscript: `2026_12_19_Hopf_Bundle_Holonomy_Bell_Correlations.tex` and matching PDF (compiled directly with pdfLaTeX, REVTeX 4.2).
- `lean-verification/`: unchanged contents of the supplied Phase II verification archive, including the original audited April 2026 TeX, complete Lean sources, pinned dependencies, both orchestration tasks, reports and logs.
- `phase-verification/`: original Phase I archive and report for historical reproducibility.
- `REVISION_NOTES.md`: editorial changes and verification boundaries.
- `SHA256SUMS.txt`: checksums of release files.

## Verification status
PARTIALLY_VERIFIED. The delivered Phase II report records 252 public theorems and 98 definitions/abbreviations, successful clean builds and no custom unproved axioms or sorryAx dependencies. The release preparation checked the source and module hashes and the recorded build/audit log hashes against the supplied manifest. Lean was not independently rerun during manuscript editing. The traceability records refer to the preserved historical source.tex, not the revised manuscript line numbers.

## Reproduction
For the PDF, run `pdflatex 2026_12_19_Hopf_Bundle_Holonomy_Bell_Correlations.tex` twice with a TeX installation containing REVTeX 4.2. For Lean, follow `lean-verification/README.md`.

The archive is prepared for author review and upload as a new Zenodo version. No DOI, license or publication status has been assigned by the editor.
