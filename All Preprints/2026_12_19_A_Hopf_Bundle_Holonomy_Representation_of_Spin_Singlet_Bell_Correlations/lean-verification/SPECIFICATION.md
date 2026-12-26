# Verification scope

This project formalizes claims in the attached revision **PRA(2)** of
*A Hopf-Bundle Holonomy Representation of Spin-Singlet Bell Correlations*,
by Andrei Preece and Boris Batenin (April 2026). The original TeX is preserved
unchanged as `source.tex`. The supplied `task.json` is archived unchanged
and names PRA(1); the user's subsequent selection of attachment (2) determines
the source for this run.

## What counts as evidence

- A checked proposition is one whose unaltered Lean statement was accepted
  in an actual build and whose axiom dependencies were audited.
- A coordinate computation is not a formal identification of global bundle
  objects. The line-integral/parallel-transport bridge and the Chern-class
  identification must be proved, not inserted as definitions or hypotheses
  hidden in a theorem called “Holonomy representation.”
- Scalar rigidity concerns precisely the stated charge family for all
  angles in [0, π]. It does not imply uniqueness among other encodings.
- The concrete finite-dimensional Born probabilities and the singlet
  symmetry are standard quantum-mechanical results, not consequences
  derived from bundle topology. The local obstruction assumes a common
  probability model for the four settings. No dynamics, signaling
  mechanism, or cosmological consequences are claimed.
- The positive flux phase follows the manuscript's convention. For
  the standard horizontal lift with A = −i⟨ψ,dψ⟩ the sign of the
  phase is opposite; complex conjugation leaves its real part unchanged.
