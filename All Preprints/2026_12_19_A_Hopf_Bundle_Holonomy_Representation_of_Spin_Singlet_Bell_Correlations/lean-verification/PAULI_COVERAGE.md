# Pauli / reduced-state coverage

Namespace: `HopfBell.Pauli`. Modules: `HopfBell/Pauli.lean` and `HopfBell/NoSignaling.lean`.

The quantum space is represented concretely by complex matrices indexed by `Fin 2`, with the two-party space indexed by `Fin 2 × Fin 2`. `tensor` is the entrywise Kronecker product. `singlet` is exactly the normalized antisymmetric ket with coefficient `1 / sqrt 2`. No matrix identities are supplied as assumptions.

| Manuscript claim | Formal result |
|---|---|
| Normalized singlet ket, Appendix density | `singlet_normalized`, `singlet_outer_product`, `density_trace` |
| Pauli trace identities | `pauli_trace`, `pauli_trace_mul` |
| Pauli commutators | `pauli_xy`, `pauli_yz`, `pauli_zx` |
| Pauli squares and dichotomic observable | `pauli_square`, `observable_square`, `observable_hermitian` |
| Equation singletdensity | `density_pauli_expansion` |
| Trace and bra-ket meanings of expectation | `expectation_as_trace` |
| Singlet correlation = minus dot product | `singlet_correlation`, `singlet_bra_ket_correlation` |
| Both reduced states equal I/2 | `reduced_A`, `reduced_B` |
| Vanishing local spin expectation | `local_expectation_A`, `local_expectation_B` |
| Diagonal SU(2) invariance | `diagonal_action_singlet`, `singlet_invariant` (stronger: any determinant-one complex 2×2 matrix) |
| Total spin annihilates singlet | `total_spin_annihilates` |
| Local measurement effects are orthogonal projections | Hermitian/idempotent via `measurementEffect_hermitian`, `measurementEffect_idempotent`; complete via `measurementEffects_complete` |
| Equation jointprob follows from Born rule | `born_joint` |
| Formula is a probability distribution for unit settings | `dot_bounds`, `jointProbability_nonnegative`, `probabilities_sum_one` |
| Both marginals equal 1/2, independent of distant setting | `marginal_A`, `marginal_B`, `no_signaling_A`, `no_signaling_B` |
| Recover correlation from joint probabilities | `probability_correlation` |

Unit settings are expressed by `dot a a = 1`, using the actual three-coordinate real dot product. Algebraic identities proved for all real triples are stronger than the unit-sphere restrictions; nonnegativity and projector idempotence explicitly retain the unit-setting hypothesis.

Scope boundary: no-signaling here is the manuscript's two-outcome local spin measurement family, not a separate theorem about arbitrary quantum channels or arbitrary POVMs. The diagonal invariance theorem does not require an external identification of an abstract Lie group; it directly checks the matrices representing the action. Physical interpretation and the choice of Born rule are not propositions established by Lean.
