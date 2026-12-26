import HopfBell.Pauli
set_option maxHeartbeats 800000

noncomputable section
namespace HopfBell.Pauli

/-- The two outcomes, indexed by a finite type to avoid informal summation. -/
def outcome (i : Fin 2) : ℝ := if i = 0 then 1 else -1

def jointProbability (a b : Fin 3 → ℝ) (i j : Fin 2) : ℝ :=
  (1-outcome i*outcome j*dot a b)/4

/-- Local spectral-effect expression; for unit settings these are the two
rank-one measurement projectors. -/
def measurementEffect (a : Fin 3 → ℝ) (i : Fin 2) : M :=
  (1/2 : ℂ) • (1 + (outcome i : ℂ) • observable a)

theorem measurementEffect_hermitian (a : Fin 3 → ℝ) (i : Fin 2) :
    (measurementEffect a i).conjTranspose = measurementEffect a i := by
  simp [measurementEffect, Matrix.conjTranspose_smul, observable_hermitian]

theorem measurementEffects_complete (a : Fin 3 → ℝ) :
    measurementEffect a 0 + measurementEffect a 1 = 1 := by
  simp [measurementEffect, outcome]
  module

theorem measurementEffect_idempotent (a : Fin 3 → ℝ)
    (ha : dot a a = 1) (i : Fin 2) :
    measurementEffect a i * measurementEffect a i = measurementEffect a i := by
  have hsq : observable a * observable a = 1 := by
    rw [observable_square, ha]
    simp
  fin_cases i <;>
    simp [measurementEffect, outcome, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.add_mul, Matrix.mul_add, hsq] <;>
    module

/-- The probability formula is obtained from the concrete Born trace, not
postulated as an additional axiom. -/
theorem born_joint (a b : Fin 3 → ℝ) (i j : Fin 2) :
    Matrix.trace (density * tensor (measurementEffect a i) (measurementEffect b j)) =
      (jointProbability a b i j : ℂ) := by
  simp [Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, density, singletNumerator, tensor, measurementEffect,
    observable, Matrix.one_apply, jointProbability, dot]
  ring_nf <;> simp [Complex.I_sq] <;> ring

theorem dot_bounds (a b : Fin 3 → ℝ) (ha : dot a a = 1) (hb : dot b b = 1) :
    -1 ≤ dot a b ∧ dot a b ≤ 1 := by
  simp only [dot] at *
  constructor
  · nlinarith [sq_nonneg (a 0+b 0), sq_nonneg (a 1+b 1), sq_nonneg (a 2+b 2)]
  · nlinarith [sq_nonneg (a 0-b 0), sq_nonneg (a 1-b 1), sq_nonneg (a 2-b 2)]

theorem jointProbability_nonnegative (a b : Fin 3 → ℝ)
    (ha : dot a a = 1) (hb : dot b b = 1) (i j : Fin 2) :
    0 ≤ jointProbability a b i j := by
  obtain ⟨hl,hu⟩ := dot_bounds a b ha hb
  fin_cases i <;> fin_cases j <;>
    norm_num [jointProbability, outcome] <;> linarith

theorem marginal_A (a b : Fin 3 → ℝ) (i : Fin 2) :
    ∑ j : Fin 2, jointProbability a b i j = 1/2 := by
  simp [Fin.sum_univ_two, jointProbability, outcome]
  ring

theorem marginal_B (a b : Fin 3 → ℝ) (j : Fin 2) :
    ∑ i : Fin 2, jointProbability a b i j = 1/2 := by
  fin_cases j <;> simp [Fin.sum_univ_two, jointProbability, outcome] <;> ring

theorem no_signaling_A (a b b' : Fin 3 → ℝ) (i : Fin 2) :
    (∑ j : Fin 2, jointProbability a b i j) =
    ∑ j : Fin 2, jointProbability a b' i j := by
  rw [marginal_A, marginal_A]

theorem no_signaling_B (a a' b : Fin 3 → ℝ) (j : Fin 2) :
    (∑ i : Fin 2, jointProbability a b i j) =
    ∑ i : Fin 2, jointProbability a' b i j := by
  rw [marginal_B, marginal_B]

theorem probabilities_sum_one (a b : Fin 3 → ℝ) :
    (∑ i : Fin 2, ∑ j : Fin 2, jointProbability a b i j) = 1 := by
  simp_rw [marginal_A]
  norm_num [Fin.sum_univ_two]

theorem probability_correlation (a b : Fin 3 → ℝ) :
    (∑ i : Fin 2, ∑ j : Fin 2,
      outcome i * outcome j * jointProbability a b i j) = -dot a b := by
  simp [Fin.sum_univ_two, jointProbability, outcome]
  ring

end HopfBell.Pauli
