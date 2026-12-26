import HopfBell.Geometry

noncomputable section
open Complex ComplexConjugate
namespace HopfBell.Geometry

/-- Algebraic characterization of fibers of normalized rank-one projectors. -/
theorem common_phase_of_projectors (z₁ z₂ w₁ w₂ : ℂ)
    (hz : z₁*conj z₁ + z₂*conj z₂ = 1)
    (hw : w₁*conj w₁ + w₂*conj w₂ = 1)
    (h11 : z₁*conj z₁ = w₁*conj w₁)
    (h12 : z₁*conj z₂ = w₁*conj w₂)
    (h21 : z₂*conj z₁ = w₂*conj w₁)
    (h22 : z₂*conj z₂ = w₂*conj w₂) :
    ∃ u : ℂ, u*conj u = 1 ∧ w₁ = u*z₁ ∧ w₂ = u*z₂ := by
  let u := conj z₁*w₁ + conj z₂*w₂
  have hw₁ : u*z₁ = w₁ := by
    calc
      _ = (z₁*conj z₁)*w₁ + (z₁*conj z₂)*w₂ := by dsimp [u]; ring
      _ = (w₁*conj w₁)*w₁ + (w₁*conj w₂)*w₂ := by rw [h11, h12]
      _ = w₁*(w₁*conj w₁ + w₂*conj w₂) := by ring
      _ = w₁ := by rw [hw]; ring
  have hw₂ : u*z₂ = w₂ := by
    calc
      _ = (z₂*conj z₁)*w₁ + (z₂*conj z₂)*w₂ := by dsimp [u]; ring
      _ = (w₂*conj w₁)*w₁ + (w₂*conj w₂)*w₂ := by rw [h21, h22]
      _ = w₂*(w₁*conj w₁ + w₂*conj w₂) := by ring
      _ = w₂ := by rw [hw]; ring
  refine ⟨u, ?_, hw₁.symm, hw₂.symm⟩
  calc
    u*conj u = (u*conj u)*(z₁*conj z₁ + z₂*conj z₂) := by rw [hz]; ring
    _ = (u*z₁)*conj (u*z₁) + (u*z₂)*conj (u*z₂) := by simp only [map_mul]; ring
    _ = 1 := by rw [hw₁, hw₂, hw]

/-- Equal Bloch data of normalized spinors gives equal rank-one projectors,
and hence exactly a common unit complex phase. -/
theorem hopf_fiber_common_phase (z₁ z₂ w₁ w₂ : ℂ)
    (hz : normSq z₁ + normSq z₂ = 1)
    (hw : normSq w₁ + normSq w₂ = 1)
    (hxy : conj z₁*z₂ = conj w₁*w₂)
    (hzcoord : normSq z₁ - normSq z₂ = normSq w₁ - normSq w₂) :
    ∃ u : ℂ, normSq u = 1 ∧ w₁ = u*z₁ ∧ w₂ = u*z₂ := by
  have h1 : normSq z₁ = normSq w₁ := by linarith
  have h2 : normSq z₂ = normSq w₂ := by linarith
  have h11 : z₁*conj z₁ = w₁*conj w₁ := by simp only [mul_conj, h1]
  have h22 : z₂*conj z₂ = w₂*conj w₂ := by simp only [mul_conj, h2]
  have h21 : z₂*conj z₁ = w₂*conj w₁ := by simpa only [mul_comm] using hxy
  have h12 : z₁*conj z₂ = w₁*conj w₂ := by
    simpa only [map_mul, conj_conj] using congrArg conj hxy
  have hz' : z₁*conj z₁ + z₂*conj z₂ = 1 := by
    simpa only [mul_conj, ← ofReal_add, ofReal_one] using congrArg (fun r : ℝ => (r : ℂ)) hz
  have hw' : w₁*conj w₁ + w₂*conj w₂ = 1 := by
    simpa only [mul_conj, ← ofReal_add, ofReal_one] using congrArg (fun r : ℝ => (r : ℂ)) hw
  obtain ⟨u, hu, hw₁, hw₂⟩ := common_phase_of_projectors z₁ z₂ w₁ w₂ hz' hw' h11 h12 h21 h22
  refine ⟨u, ?_, hw₁, hw₂⟩
  exact_mod_cast (show (normSq u : ℂ) = 1 by simpa only [mul_conj] using hu)

/-- Complete fiber characterization for the explicit real-coordinate Hopf map.
This is an algebraic statement; it does not assert local triviality of a bundle. -/
theorem hopf_fiber_iff (z₁ z₂ w₁ w₂ : ℂ)
    (hz : normSq z₁ + normSq z₂ = 1)
    (hw : normSq w₁ + normSq w₂ = 1) :
    (hopfX z₁.re z₁.im z₂.re z₂.im = hopfX w₁.re w₁.im w₂.re w₂.im ∧
     hopfY z₁.re z₁.im z₂.re z₂.im = hopfY w₁.re w₁.im w₂.re w₂.im ∧
     hopfZ z₁.re z₁.im z₂.re z₂.im = hopfZ w₁.re w₁.im w₂.re w₂.im) ↔
    ∃ u : ℂ, normSq u = 1 ∧ w₁ = u*z₁ ∧ w₂ = u*z₂ := by
  constructor
  · rintro ⟨hx, hy, hzcoord⟩
    have hxy : conj z₁*z₂ = conj w₁*w₂ := by
      apply Complex.ext
      · simp only [mul_re, conj_re, conj_im]
        unfold hopfX at hx
        nlinarith
      · simp only [mul_im, conj_re, conj_im]
        unfold hopfY at hy
        nlinarith
    have hzc : normSq z₁ - normSq z₂ = normSq w₁ - normSq w₂ := by
      simp only [normSq_apply]
      unfold hopfZ at hzcoord
      nlinarith
    exact hopf_fiber_common_phase z₁ z₂ w₁ w₂ hz hw hxy hzc
  · rintro ⟨u, hu, rfl, rfl⟩
    have hu' : u.re^2 + u.im^2 = 1 := by
      simpa only [normSq_apply, pow_two] using hu
    obtain ⟨hx, hy, hzc⟩ :=
      hopf_phase_invariant z₁.re z₁.im z₂.re z₂.im u.re u.im hu'
    constructor
    · simpa only [mul_re, mul_im, add_comm] using hx.symm
    constructor
    · simpa only [mul_re, mul_im, add_comm] using hy.symm
    · simpa only [mul_re, mul_im, add_comm] using hzc.symm

end HopfBell.Geometry
