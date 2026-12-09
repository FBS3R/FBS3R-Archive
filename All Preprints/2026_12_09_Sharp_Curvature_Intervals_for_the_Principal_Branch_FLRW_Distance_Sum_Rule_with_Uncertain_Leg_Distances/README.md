# Sharp curvature intervals for the principal-branch FLRW distance-sum rule with uncertain leg distances

Andrei Preece and Boris Batenin · Preprint 1.0 · 9 December 2026

The [PDF](Sharp_Curvature_Intervals_for_the_Principal_Branch_FLRW_Distance_Sum_Rule_with_Uncertain_Leg_Distances.pdf) contains the paper. Its [LaTeX source](Sharp_Curvature_Intervals_for_the_Principal_Branch_FLRW_Distance_Sum_Rule_with_Uncertain_Leg_Distances.tex) includes the bibliography. To rebuild with TeX Live, run pdfLaTeX twice on the source file. Citation metadata are in [CITATION.cff](CITATION.cff).

## Proofs and exact arithmetic

The [public proof index](https://github.com/FBS3R/FBS3R-Research-Archive/blob/14dd99849c27cb9fb765f7955822527a14a122be/APEX/Manuscripts/2026_12_08_Exact_Inference_and_Curvature/PROOF_INDEX.md) maps the paper to its Lean results under manuscript ID **APEX-2026-12-08-03**. The [research archive README](https://github.com/FBS3R/FBS3R-Research-Archive/blob/14dd99849c27cb9fb765f7955822527a14a122be/APEX/Manuscripts/2026_12_08_Exact_Inference_and_Curvature/README.md) locates the paper within the project.

| Lean source record | Scope reported by the proof index |
|---|---|
| [Principal branch](https://github.com/4vmp5pkwz4-pixel/Lean/tree/945602ada8f23f335e248fda2e3399092b2c9335/APEX_DIRECTOR/Research/FLRWBranchR31) | Rational branch equivalence, fixed-leg monotonicity and sharp one-leg bounds. |
| [Joint intervals](https://github.com/4vmp5pkwz4-pixel/Lean/tree/e258fe002ee5a17754bf3cada0e873fbcd68adfc/APEX_DIRECTOR/Research/FLRWJointIntervalLadderVerified) | Rational floor and equality condition, box attainment, quantitative gap and sharp below-line minimum. |

The four joint-interval declarations are `flrwPrincipalScaledFloor`, `flrwJointBoxFloorAttained`, `flrwJointBoxQuantitativeGap` and `flrwJointBoxBelowExact`.

The two Lean source directories require repository access. The public index records Lean 4.36.0 and Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The paper gives the analytic proof of the complete interval image for real inputs.

Public Python checks cover the [joint-interval example](https://github.com/FBS3R/FBS3R-Research-Archive/blob/14dd99849c27cb9fb765f7955822527a14a122be/APEX/Manuscripts/2026_12_08_Exact_Inference_and_Curvature/verify_exact.py) and the [positive-gap example](https://github.com/FBS3R/FBS3R-Research-Archive/blob/14dd99849c27cb9fb765f7955822527a14a122be/APEX/Manuscripts/2026_12_08_Exact_Inference_and_Curvature/verify_revision3.py). The latter gives an exact minimum of −2/9 for a squared total distance of 4 and both squared legs in [1, 3/2].
