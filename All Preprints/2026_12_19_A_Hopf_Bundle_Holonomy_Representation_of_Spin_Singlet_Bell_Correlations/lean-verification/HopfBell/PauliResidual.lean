import HopfBell.Pauli

namespace HopfBell.Pauli
open Matrix
noncomputable section

def cross (a b : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![a 1*b 2-a 2*b 1, a 2*b 0-a 0*b 2, a 0*b 1-a 1*b 0]

theorem observable_product (a b : Fin 3 → ℝ) :
    observable a * observable b =
      ((dot a b : ℝ) : ℂ) • (1 : M) + Complex.I • observable (cross a b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [observable, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, dot, cross] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

/-- The characteristic determinant, without assuming the vector is a unit. -/
theorem observable_characteristic_det (a : Fin 3 → ℝ) (lam : ℂ) :
    Matrix.det (observable a - lam • (1 : M)) = lam^2 - (dot a a : ℂ) := by
  simp [Matrix.det_fin_two, observable, dot, Matrix.one_apply]
  ring_nf
  simp [Complex.I_sq]
  ring

/-- Exact dichotomic spectrum in the finite-matrix characteristic-determinant form. -/
theorem observable_dichotomic_spectrum (a : Fin 3 → ℝ) (ha : dot a a = 1) (lam : ℂ) :
    Matrix.det (observable a - lam • (1 : M)) = 0 ↔ lam = 1 ∨ lam = -1 := by
  rw [observable_characteristic_det, ha, Complex.ofReal_one,
      show lam^2-1=(lam-1)*(lam+1) by ring, mul_eq_zero]
  constructor
  · intro h
    rcases h with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  · rintro (rfl | rfl) <;> simp

end
end HopfBell.Pauli
