# Exact Diamond Distance to Equilibrium for a Qubit Generalized-Amplitude-Damping Channel

Independent research package, assembled 9 November 2026.

## Primary paper

- `PAPER/Exact_GAD_PRA_LEAN_VERIFIED.pdf`
- `PAPER/Exact_GAD_PRA_LEAN_VERIFIED.tex`

Title: **Exact Diamond Distance to Equilibrium for a Qubit Generalized-Amplitude-Damping Channel** (six-page manuscript, dated 5 November 2026).
The original article files have not been edited or recompiled.

## Parent / foundational research

- `PARENT_RESEARCH/BINDU_Quantum_Event_Certificates_Full.pdf`
- `PARENT_RESEARCH/BINDU_Quantum_Event_Certificates_Full.tex`

Title: **Quantum-event reachability certificates, dissipative mixing, and formally verified coherence benchmarks**; Andrei Preece and Boris Batenin; 34 pages.
These are the separately supplied parent-research files. The PDF uses the
original two-column layout, and the supplied TeX is a fixed-layout rendition.
They are included for research context and traceability, not as evidence that
every result in the 34-page work is verified by the GAD Lean theorem.
No publication DOI has been assumed or invented.

## Formal evidence and reproducibility inputs

- `LEAN/PhysicalExactDiamond.LEAN_VERIFIED.lean`: the consolidated exact-GAD
  source, preserved byte-for-byte.
- `PROOFS/BinduEventInterface/`: all 53 historical project Lean modules,
  retained together so that source hashes and local imports can be checked.
  Some names contain `Candidate`; inclusion is NOT a certification of each
  module's mathematical claims. The dependency files are preserved together
  rather than selectively deleting modules needed for historical traceability.
- `CERTIFICATION/`: original dependency hash list, historical full terminal
  transcript, original historical overall manifest, and final-success extract.
- `TOOLS/REPLAY_EXACT_GAD_MAC.py`: original author-supplied replay runner;
  requires the compatible, external Lake project and its pinned Mathlib.
- `TOOLS/VERIFY_PACKAGE.py`: integrity checker for this packaged layout.
- `AUDIT/FORMAL_EVIDENCE.md`: historical evidence note from the original
  supplied release. It refers to the former two-paper archive in one scope
  paragraph; that reference is provenance, NOT an included second paper.
- `AUDIT/PACKAGE_COMPLETENESS.md`: this first-paper archive's actual scope,
  missing dependencies, and verification limitations.
- `AUDIT/RELEASE_PROVENANCE.json`: file-level packaging origin and inputs.

## Check integrity

From the extracted top-level folder:

```sh
python3 TOOLS/VERIFY_PACKAGE.py
```

This verifies the SHA-256 inventory, preserved source and dependency hashes,
and local project imports. It does NOT execute Lean or verify all mathematics.
The original replay runner requires an additional historical Lake project:

```sh
python3 TOOLS/REPLAY_EXACT_GAD_MAC.py /absolute/path/to/CURRENT
```

See `AUDIT/PACKAGE_COMPLETENESS.md` before interpreting historical success logs.

## Scope and integrity

The two-page **BINDU–VECTRA** short manuscript is intentionally NOT included;
it is to receive its own package after this one is reviewed. The parent
work appears here as research context and can also be published separately.
All delivered PDFs, TeX documents, Lean proof files, historical certification
receipts and original tools are unchanged at the byte level. This package's
README, completeness note, provenance record and SHA-256 manifest are new.
