# Completeness and verification scope — Exact GAD package

Review date: 9 November 2026. This is a review/archival package, not an
independent assertion that the entire manuscript or parent research has
been formally proven or that the original Lean kernel replay has been run.

## Present and intact

- The six-page exact-GAD article in original PDF and LaTeX form.
- A 34-page broader foundational research document in PDF and LaTeX form,
  newly supplied for this archival split. The presence of the parent work
  is contextual; it does not extend the scope of existing formal proofs.
- The consolidated accepted exact-GAD Lean file, 53 historical source
  modules, original terminal transcript and its reported success excerpt,
  SHA-256 dependency records, replay runner and archive integrity checker.
- A new SHA-256 manifest covering the complete content of THIS package.

## Verified by this assembly process

- Original archive files were copied without changes to their contents.
- The supplied parent PDF and TeX were copied without changes to their contents.
- Manifest hashes and supplied historical proof/dependency hashes were tested
  using `TOOLS/VERIFY_PACKAGE.py` on the assembled extracted package.
- Import-path presence is checked; Mathlib and the original pinned toolchain
  are not included.

## What the historical record supports

The author-supplied final terminal extract reports `LEAN_EXIT=0` and standard
axiom summaries for eight named theorems including
`BinduGADFinal.physical_gad_exact_diamond`. The exact supplied Lean source
is hash-identified in `AUDIT/FORMAL_EVIDENCE.md`. This is a report of a past
run, NOT a fresh independent Lean replay; the separate raw compiler log was
not supplied. The proof target is the physical single-qubit finite-ancilla
norm equality under the source's definitions, not every assertion in the
parent work or every corollary in the manuscript.

## Gaps and publication considerations

1. The original compatible Lake project is missing: no `lean-toolchain`,
   `lakefile.lean` or `lake-manifest.json` is supplied. Exact Mathlib pins
   and an independent, reproducible Lean kernel replay remain outstanding.
2. The separate raw final compiler log referenced by the historical
   terminal transcript is absent. The included full terminal transcript
   and the final extract are reported evidence rather than raw compiler
   output independently generated during this archival split.
3. The six-page article refers to an archive inventory of 8,469 extracted
   files, which was not among the supplied material. Historical inventories
   are included only as historical provenance; the new manifest inventories
   this archive alone.
4. The six-page article's author, affiliation and public-identifier
   placeholders remain in its original PDF and TeX. They were not altered
   without authorization. No DOI has been invented for the parent work.
5. Additional SDP and multiqubit conclusions are not automatically covered
   by the reported Lean theorem. Neither the parent research's other
   results nor the entire source dependency set has been individually
   certified by this assembly step.
6. The parent PDF and fixed-layout LaTeX have matching displayed research
   title and author metadata; a new PDF compilation and page-by-page
   source-versus-PDF comparison were not performed.

## Paper split and preservation decision

The separate BINDU–VECTRA manuscript is intentionally omitted from this
first package. Its formal-verification artifacts should be audited on
its own before the second package is assembled. This first ZIP retains
all 53 supplied project modules because they form the supplied historical
integrity/replay context; stripping them would invalidate those receipts
without a new dependency analysis and fresh toolchain replay.
