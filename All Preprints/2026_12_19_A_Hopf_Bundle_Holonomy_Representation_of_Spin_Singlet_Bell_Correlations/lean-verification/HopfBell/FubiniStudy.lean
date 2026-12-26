import HopfBell.Geometry

namespace HopfBell.FubiniStudy
open Geometry

/-- Hermitian overlap of the two complex pairs, in real coordinates. -/
def overlap (a b c d e f g h : ℝ) : ℂ :=
  ⟨a*e+b*f+c*g+d*h, a*f-b*e+c*h-d*g⟩

theorem overlap_norm_sq (a b c d e f g h : ℝ)
    (hu : a^2+b^2+c^2+d^2=1) (hv : e^2+f^2+g^2+h^2=1) :
    ‖overlap a b c d e f g h‖^2 =
      (1 + (hopfX a b c d * hopfX e f g h +
        hopfY a b c d * hopfY e f g h +
        hopfZ a b c d * hopfZ e f g h)) / 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  unfold overlap hopfX hopfY hopfZ
  calc
    _ = ((a^2+b^2+c^2+d^2)*(e^2+f^2+g^2+h^2) +
      (2*(a*c+b*d)*(2*(e*g+f*h)) + 2*(a*d-b*c)*(2*(e*h-f*g)) +
      (a^2+b^2-c^2-d^2)*(e^2+f^2-g^2-h^2))) / 2 := by dsimp; ring
    _ = _ := by rw [hu, hv]; ring

/-- The projective distance formula when the Bloch scalar product is cos θ. -/
theorem fs_half_angle (a b c d e f g h θ : ℝ)
    (hu : a^2+b^2+c^2+d^2=1) (hv : e^2+f^2+g^2+h^2=1)
    (hθ₀ : 0 ≤ θ) (hθπ : θ ≤ Real.pi)
    (hd : hopfX a b c d * hopfX e f g h + hopfY a b c d * hopfY e f g h +
      hopfZ a b c d * hopfZ e f g h = Real.cos θ) :
    Real.arccos ‖overlap a b c d e f g h‖ = θ / 2 := by
  have hc : 0 ≤ Real.cos (θ / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  have hs := overlap_norm_sq a b c d e f g h hu hv
  rw [hd, show θ = 2 * (θ / 2) by ring, Real.cos_two_mul] at hs
  have hn : ‖overlap a b c d e f g h‖ = Real.cos (θ / 2) := by
    have hh : ‖overlap a b c d e f g h‖^2 = (Real.cos (θ / 2))^2 := by linarith
    have he := sq_eq_sq_iff_eq_or_eq_neg.mp hh
    rcases he with he | he
    · exact he
    · linarith [norm_nonneg (overlap a b c d e f g h)]
  rw [hn, Real.arccos_cos (by linarith : 0 ≤ θ / 2) (by linarith [Real.pi_pos])]

end HopfBell.FubiniStudy
