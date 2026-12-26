# Formal Verification in Lean 4 of A Hopf-Bundle Holonomy Representation of Spin-Singlet Bell Correlations

**Final status: PARTIALLY_VERIFIED.** The compilation and axiom records validate
the formalized statements, not all mathematical claims in the preprint.

## Source and execution

The user selected the attached PRA(2) TeX. It is included byte-for-byte as
`source.tex`. SHA-256:
`0a83d0bd6eeb25b626faa8bd22ea0467f5d8a9a38920902ec17650760f78ad23`.
The original orchestration JSON is also preserved. Its filename suffix (1) is
superseded by the user's selection. Lean 4.19.0 (commit `6caaee842e94`) and
mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b` were used.
The project-local outputs were removed from the build path before the final
`lake build`; the pinned mathlib dependency cache was retained.
See `build.log`, `axiom_audit.txt`, and `verification_manifest.json`.

## Kernel-checked results

- **Spin singlet and probabilities.** Explicit normalized singlet, Pauli
  matrix traces and density expansion, trace/bra-ket expectation `−a·b`,
  both reduced states, projective effects, joint Born probabilities and
  uniform marginals. Diagonal determinant-one invariance, total-spin
  generators, and separate SO(3) invariance of the scalar kernel.
- **Charge rigidity.** For every integer q, agreement of
  `cos(q(π−θ))` with `−cos θ` on all of `[0,π]` iff q=+1 or q=−1.
  The Chebyshev proof identifies the polynomial with X using an infinite
  interval and proves the degree and leading coefficient by recurrence.
  The independent analytic proof excludes |q|≥2 using the first minimum at
  π/|q| and strict antitonicity on [0,π], and separately excludes q=0.
  Neither proof assumes the other. The positive sign is a convention, not
  selected by the real kernel.
- **CHSH.** Algebraic operator-square identity and general C*-ring
  operator-norm bound for self-adjoint involutions with commuting wings;
  singlet bound, exact normalized witness at −2√2, and the obstruction to
  both deterministic local responses and bounded stochastic conditional means
  with one common probability measure and integrable products.
- **Coordinate geometry.** Hopf normalization and exact unit-phase fibers;
  section formulas and Berry coefficients; exact area, flux and normalized
  coordinate flux; ordinary chart Stokes for rectangular parameters and the
  limit of the regularized boundary exponentials; Fubini–Study overlap and
  half-angle formulas in coordinates. The independently calculated singlet
  expectation equals the real coordinate-flux phase, including endpoint
  values. A closed latitude has an explicit local scalar horizontal
  transport solution with the same real endpoint phase.

## What is not verified

The latitude is **not** the specified meridian-lune boundary. The formalized
chart Stokes identity and regularized limit are **not** a proof that this
limit equals the globally defined parallel transport of that boundary.
The global principal-bundle construction, continuous projective
identification/local trivializations, patching across poles, topological
Chern-class identification, and tensor/dual bundle curvature construction
remain unresolved. The normalized iterated curvature integral equals one;
it is not relabeled here as a formally certified Chern class. The formal
angle and phase identities do not establish uniqueness of geometric loop
representatives. The dynamical Noether interpretation would require actual
symmetric dynamics. Other statement-level limitations appear in the
traceability records.

For A = −i⟨ψ,dψ⟩, the usual horizontal-lift scalar equation uses −iA,
whereas the paper uses the positive exponential. This is a distinction
between a holonomy and its inverse under that choice of convention. It
does not change the real-part identity. See `INDEPENDENT_REVIEW.md`.

## Reproduction and audit

See `README.md`. `TRACEABILITY.md` and `claims.json` map source locations
to exact declarations or specific uncovered obligations. The public
declaration inventory and transitive axiom audit count auxiliary theorems
as well as main results; that count is not a count of manuscript claims.

Final run evidence: clean `lake build` exited successfully, with only tactic
style warnings. All **106 public declarations** were audited. The union of
transitive axiom dependencies is `Classical.choice`, `Quot.sound`, and
`propext`; none depends on `sorryAx` or custom axioms. The traceability
inventory has **9 verified claim groups**, **8 partially formalized**,
**1 not formalized**, and **2 outside formal scope**.
