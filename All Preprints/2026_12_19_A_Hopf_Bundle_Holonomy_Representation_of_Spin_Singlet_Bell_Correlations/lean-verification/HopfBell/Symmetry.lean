import Mathlib

/-! Rotational invariance of the scalar singlet law. These are kinematic
identities, not a dynamical Noether theorem or a conservation-in-time claim. -/
namespace HopfBell.Symmetry
open Matrix

abbrev Direction := Fin 3 → ℝ

def correlation (a b : Direction) : ℝ := -(a ⬝ᵥ b)

theorem correlation_coordinates (a b : Direction) :
    correlation a b = -(a 0 * b 0 + a 1 * b 1 + a 2 * b 2) := by
  simp [correlation, dotProduct, Fin.sum_univ_succ]
  ring

/-- Orthogonal matrices preserve the actual coordinate scalar product. -/
theorem dot_rotational_invariance (R : Matrix (Fin 3) (Fin 3) ℝ)
    (hR : R.transpose * R = 1) (a b : Direction) :
    (R *ᵥ a) ⬝ᵥ (R *ᵥ b) = a ⬝ᵥ b := by
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hR, one_mulVec]

/-- Includes improper rotations as well: determinant one is not needed. -/
theorem scalar_rotational_invariance (R : Matrix (Fin 3) (Fin 3) ℝ)
    (hR : R.transpose * R = 1) (a b : Direction) :
    correlation (R *ᵥ a) (R *ᵥ b) = correlation a b := by
  unfold correlation
  rw [dot_rotational_invariance R hR]

/-- The manuscript's SO(3) specialization, using mathlib's matrix group. -/
theorem scalar_SO3_invariance (R : Matrix (Fin 3) (Fin 3) ℝ)
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (a b : Direction) :
    correlation (R *ᵥ a) (R *ᵥ b) = correlation a b := by
  apply scalar_rotational_invariance
  have h := (Matrix.mem_specialOrthogonalGroup_iff.mp hR).1
  have h' := Matrix.mem_unitaryGroup_iff'.mp h
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h'

/-- For unit directions this is their relative angle; invariance itself
holds for every coordinate pair and does not assume normalization. -/
noncomputable def relativeAngle (a b : Direction) : ℝ := Real.arccos (a ⬝ᵥ b)

theorem relativeAngle_rotational_invariance (R : Matrix (Fin 3) (Fin 3) ℝ)
    (hR : R.transpose * R = 1) (a b : Direction) :
    relativeAngle (R *ᵥ a) (R *ᵥ b) = relativeAngle a b := by
  unfold relativeAngle
  rw [dot_rotational_invariance R hR]

/-- Every scalar construction depending only on relative angle inherits
rotation invariance, including the paper's real holonomy expression. -/
theorem angle_function_rotational_invariance (f : ℝ → ℝ)
    (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : R.transpose * R = 1)
    (a b : Direction) :
    f (relativeAngle (R *ᵥ a) (R *ᵥ b)) = f (relativeAngle a b) := by
  rw [relativeAngle_rotational_invariance R hR]
end HopfBell.Symmetry
