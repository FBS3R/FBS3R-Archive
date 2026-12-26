import HopfBell.Geometry

namespace HopfBell.Geometry

/-- North-chart latitude in Bloch coordinates (not the meridian lune boundary). -/
noncomputable def latitude (t p : ℝ) : ℝ × ℝ × ℝ :=
  (Real.sin t * Real.cos p, Real.sin t * Real.sin p, Real.cos t)

theorem latitude_closed (t : ℝ) : latitude t (2 * Real.pi) = latitude t 0 := by
  simp [latitude, Real.cos_two_pi, Real.sin_two_pi]

/-- Scalar horizontal equation along a latitude: χ'(p) = -i Aφ χ(p),
with Aφ derived from the manuscript's normalized local section. -/
noncomputable def latitudeHorizontal (t p : ℝ) : ℂ :=
  Complex.exp ((p : ℂ) * (-(berryCoefficient t : ℂ) * Complex.I))

theorem latitude_horizontal_initial (t : ℝ) : latitudeHorizontal t 0 = 1 := by
  simp [latitudeHorizontal]

theorem latitude_horizontal_derivative (t p : ℝ) :
    HasDerivAt (latitudeHorizontal t)
      ((-(berryCoefficient t : ℂ) * Complex.I) * latitudeHorizontal t p) p := by
  unfold latitudeHorizontal
  simpa [mul_comm] using
    ((Complex.ofRealCLM.hasDerivAt (x := p)).mul_const
      (-(berryCoefficient t : ℂ) * Complex.I)).cexp

/-- A north-chart latitude realizing the needed real transport phase.
The cap latitude is selected using cos(t)=θ/π and is not the prescribed lune. -/
theorem latitude_horizontal_kernel (θ : ℝ) (h0 : 0 ≤ θ) (hπ : θ ≤ Real.pi) :
    (latitudeHorizontal (Real.arccos (θ / Real.pi)) (2 * Real.pi)).re = -Real.cos θ := by
  have hd0 : 0 ≤ θ / Real.pi := div_nonneg h0 Real.pi_pos.le
  have hd1 : θ / Real.pi ≤ 1 := (div_le_iff₀ Real.pi_pos).mpr (by simpa using hπ)
  have hc : Real.cos (Real.arccos (θ / Real.pi)) = θ / Real.pi :=
    Real.cos_arccos (by linarith) hd1
  have he : (((2 * Real.pi : ℝ) : ℂ) *
      (-(berryCoefficient (Real.arccos (θ / Real.pi)) : ℂ) * Complex.I)) =
      (↑(-(Real.pi - θ)) : ℂ) * Complex.I := by
    unfold berryCoefficient
    rw [hc]
    push_cast
    field_simp [Real.pi_ne_zero, show (Real.pi : ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero]
    <;> ring
  unfold latitudeHorizontal
  rw [he]
  simp [Complex.exp_re, Real.cos_sub, Real.cos_pi, Real.sin_pi]

end HopfBell.Geometry
