# Hopf–Bell verification: Phase II (v0.2)

**Result: PARTIALLY_VERIFIED.** Phase II verifies the actual two-meridian
construction, not just its coordinate limit. It does not certify every
global geometric and topological claim in the manuscript.

## Baseline and replay

The source is the identical user-selected TeX (2):
`0a83d0bd6eeb25b626faa8bd22ea0467f5d8a9a38920902ec17650760f78ad23`
(SHA-256). Replayed the Phase I project from its delivered ZIP against Lean
4.19.0 and mathlib at `c44e0c8ee63ca166450922a373c7409c5d26b00b`.
All existing Lean module sources remain byte-identical; the root module
adds imports only. The original root and Lake file are archived separately.
The original TeX and both orchestration files remain unchanged.

## Principal new results

- **Concrete topological Hopf bundle.** The actual Circle action on
  normalized complex pairs is continuous, free, and transitive in each
  fiber. Two equivariant product homeomorphisms, with projection and open
  cover proved, realize the bundle locally. The normalized-ray quotient
  is homeomorphic to the Bloch sphere. Compactness of both total and base
  spaces is proved.
- **Berry connection data.** The ambient Berry form is invariant under
  constant unit phase and normalized on the vertical generator. The
  northern and southern pullbacks agree by the computed gauge change and
  give the same curvature. Scalar horizontal ODE existence, uniqueness
  on an interval, composition, reversal, and gauge laws are checked.
- **Actual meridian lift.** The two meridians form a closed curve. The
  unit lift projects onto that curve, has horizontal derivative on both
  arms and joins continuously at the south pole. Its endpoint multiplier
  is e⁻ⁱʷ, extracted from the lifted spinor. Its inverse is the paper's
  positive phase and equals the separately calculated curvature phase.
  The regularized chart integrals converge to this same phase. Both
  choices have real part −cos θ when w = π−θ, including the endpoints.
  The trace of the singlet observable is linked to this actual phase
  by Lean, not by defining a phase to equal the correlation.
- **Winding and charge.** The continuous equatorial Circle map has
  unique winding q, which equals the normalized coordinate curvature
  flux. Multiplication and inversion of transition data implement the
  addition and negation laws. Integer powers of the computed meridian
  multiplier are tied to the charged flux expression and to both Phase I
  rigidity proofs.
- **Remaining Pauli algebra.** The general dot-plus-cross product identity
  and exact dichotomic characteristic determinant are checked.

## Limits

The proof for the explicit meridian path is not a global arbitrary-loop
Stokes theorem. Uniqueness for a scalar chart equation does not alone give
uniqueness among all competing geometric lifts crossing the poles. The
global degree argument making solid-angle representatives surface
independent has no Lean proof here. Neither a cohomological first Chern class
identification nor the actual tensor and dual line bundle isomorphisms has
been proved. The topology of the concrete normalized-ray quotient is not a
proof of its smooth structure, of all stated homotopy claims or of an
intrinsic Fubini–Study metric. The source orientation issue is documented
separately, without editing the manuscript.

## Evidence and continuation

`build.log` records the clean rebuild and `axiom_audit.txt` the transitive
axiom check of all public theorem declarations. The logs from the separate
fresh Phase I replay and prior integrated Phase II build are also included.
Use `TRACEABILITY.md` and `remaining_obligations.json` for exact
checked/unchecked boundaries. `GEOMETRIC_PROOF_AUDIT.md` and
`PHASE_II_INDEPENDENT_REVIEW.md` distinguish geometric proofs from
coordinate computations and convention-dependent claims.

Final evidence: both the initial integrated build and the clean rebuild passed. The audit covered **252 public theorems** and **98 public definitions/abbreviations**. All 106 Phase I theorem names are preserved, with 146 new public theorems. The only transitive axioms detected were `Classical.choice`, `Quot.sound`, and `propext`; none of the audited declarations depends on `sorryAx` or custom unproved axioms.
