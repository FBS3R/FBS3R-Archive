# Phase III — Concrete Hopf–Bell representation and integer-charge verification

**Andrei Preece and Boris Batenin — December 2026**  
**Formal verification supplement v0.3 — scope-limited result**

## Result

The geometric core of the two-meridian Hopf–Bell representation is now checked
in a concrete normalized-spinor / sphere model, including uniqueness of every
admissible horizontal lift across the pole and independence of the initial
phase. An actual topological complex line bundle has been constructed for every
integer charge; its equatorial transition, fiberwise tensor and dual
identifications, and a continuous lifted two-meridian curve with the prescribed
local horizontal equation are checked. The charge-rigidity predicate can now
be expressed using the endpoint of that curve in the actual bundle.

This is a finite verification milestone, not a proof of every background
statement about arbitrary loops, differential geometry or characteristic
classes in the manuscript. The original source has not been edited.

## Reproduction and provenance

- Lean 4.19.0; mathlib v4.19.0 at commit
  `c44e0c8ee63ca166450922a373c7409c5d26b00b`.
- Exact original PRA(2) source SHA-256:
  `0a83d0bd6eeb25b626faa8bd22ea0467f5d8a9a38920902ec17650760f78ad23`.
- Phase II replayed from the Zenodo release. All 23 prior module files
  and the source TeX retain their exact prior hashes. The former root and
  audit files are preserved under `phase-ii-evidence/`; the root has only
  been extended by three imports.
- The new project has 322 public theorem declarations and 122 explicit public
  definitions/abbreviations (444 audited declarations), versus 252 and 98
  in Phase II. These are counts of source declarations, not counts of
  independent manuscript results.
- Clean rebuild and dependency audit: see `verification_manifest.json`,
  `build.log`, `axiom_audit.txt`, and the two declaration inventories.
  No project binaries or mathlib caches are distributed.

## New kernel-checked mathematics

| Component | New exact checked declarations |
|---|---|
| Arbitrary admissible lifts differ by a constant relative phase | `HopfBell.LiftUniqueness.meridian_relative_phase_constant`, `meridian_lifts_differ_by_initial_phase` |
| Uniqueness for a fixed initial spinor and endpoint independence | `HopfBell.LiftUniqueness.meridian_lift_unique`, `meridian_endpoint_gauge_independent` |
| All integer-charge complex line bundles | `HopfBell.ChargedBundle.lineCore`, `line_is_vector_bundle`, `line_local_change` |
| Actual original Hopf-chart transition, not just an equatorial scalar | `HopfBell.ChargedBundle.hopf_transition_actual` |
| Actual fiberwise tensor and dual linear equivalences, commuting with all chart transitions | `HopfBell.ChargedBundle.tensorFiberEquiv`, `tensorFiberEquiv_natural`, `dualFiberEquiv`, `dualFiberEquiv_natural` |
| Actual clutching winding and normalized coordinate flux | `HopfBell.ChargedBundle.line_clutching_winding`, `line_clutching_flux` |
| Continuous curve in the charged total space, including pole and chart joins | `HopfBell.ChargedTransport.chargedLift_cont`, `chargedLift_projects`, `first_join`, `second_join` |
| Horizontal local coefficients for the meridians | `HopfBell.ChargedTransport.chargedLift_parallel_first`, `chargedLift_parallel_middle`, `chargedLift_parallel_last` |
| Endpoint of actual charged lift, for arbitrary initial fiber coordinate | `HopfBell.ChargedTransport.chargedLift_endpoints` |
| Exact Pauli singlet representation by actual charge-one lift | `HopfBell.ChargedTransport.singlet_equals_charged_lift` |
| Charge rigidity stated on the actual charged curve | `HopfBell.ChargedTransport.charged_meridian_rigidity` |

### Geometry and sign

For the fixed two-meridian loop, write w = π − θ. In real quadruple spinor
coordinates a lift is admissible if it is normalized, continuous on both closed
arms, projects to the prescribed base loop, and has a horizontal derivative in
the interior of each arm. The relative complex pairing of any two such lifts
has derivative zero on each open arm, and the same value at the shared pole.
The endpoint therefore acts on *every* initial spinor by multiplication by
exp(−iw). Its inverse is the positive-phase convention used by the paper;
their real parts agree.

The charged bundle is a Mathlib `VectorBundleCore ℂ Directions ℂ Bool`.
Its north-to-south factor is the q-th integral power of the unit complex
number (x+iy)/|x+iy| on the overlap. Its opposite transition is the inverse.
Both open charts, coverage, continuity, linearity and cocycle identities
are checked. The charge-one transition is exactly the south phase of the
actual north section in the earlier Hopf bundle.

The charged curve switches from the north to south chart at the first equator
(azimuth 0), remains in the south chart through the south pole, switches
back at the second equator (azimuth w), and returns to the north pole. Its
local coordinates are constant in each chart, solving the zero local
coefficient equation on meridians; the two joins use the actual transition
maps. Consequently its final north coordinate is exp(−iqw) times its initial
coordinate. Taking the real part of the inverse endpoint for initial coordinate
1 gives exactly the singlet kernel for all θ ∈ [0,π] if and only if q = ±1.

## Boundaries of this result

- The charge-one lift uniqueness is for the precise class defined by
  `MeridianAdmissible`, not for arbitrary loop families or unspecified
  notions of regularity. Charged curve existence, local horizontality, and
  endpoint are checked; a general uniqueness theorem for all competing
  charged curves or all chart subdivisions is not supplied.
- The fiberwise tensor/dual linear isomorphisms and their gluing naturality
  are checked. No separate general tensor-bundle topology or global
  homeomorphism of independently constructed tensor/dual total spaces is
  asserted.
- The integer winding of the actual line-bundle clutching map equals the
  normalized coordinate curvature flux. Identification with an independently
  constructed cohomological first Chern class is not formalized. A search
  in the pinned Mathlib source did not find an existing first-Chern-class
  API to use for this step. This is a scope/infrastructure boundary, not a
  detected counterexample to the manuscript.
- General global Stokes for arbitrary loops, comparison of spanning
  surfaces via integer degree, intrinsic smooth connection and CP¹
  metric, and homotopy-group claims remain beyond the checked construction.
- Formal verification is not a novelty assessment, experimental test, or
  peer review.

## Suggested publication statement

> The concrete two-meridian Hopf-bundle representation of the spin-singlet
> correlation, uniqueness and initial-phase independence of its horizontal
> lift, and integer-charge rigidity for constructed topological line bundles
> are machine-checked in Lean 4. The clutching winding is proved equal to the
> normalized coordinate curvature flux. General arbitrary-loop Stokes and the
> independent cohomological identification with the first Chern class are not
> included in this verification.

This milestone does not require opening an automatic fourth verification
phase. A complete formalization of the broader background statements would be
a separate, explicitly scoped undertaking.
