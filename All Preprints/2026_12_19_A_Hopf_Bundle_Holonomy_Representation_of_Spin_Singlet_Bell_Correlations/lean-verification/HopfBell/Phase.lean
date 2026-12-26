import HopfBell.ChernRigidity

namespace HopfBell

/-- Scalar phase of a charged flux. This is not a definition of parallel transport. -/
noncomputable def fluxPhase (q : ℤ) (Ω : ℝ) : ℂ :=
  Complex.exp ((↑((q : ℝ) * (Ω / 2)) : ℂ) * Complex.I)

theorem fluxPhase_real (q : ℤ) (Ω : ℝ) :
    (fluxPhase q Ω).re = Real.cos ((q : ℝ) * (Ω / 2)) := by
  simp [fluxPhase, Complex.exp_re]

theorem fluxPhase_lune_real (q : ℤ) (θ : ℝ) :
    (fluxPhase q (2 * (Real.pi - θ))).re = chargedLuneKernel q θ := by
  rw [fluxPhase_real]
  unfold chargedLuneKernel
  congr 2
  ring

theorem fluxPhase_period (q k : ℤ) (Ω : ℝ) :
    fluxPhase q (Ω + (k : ℝ) * (4 * Real.pi)) = fluxPhase q Ω := by
  unfold fluxPhase
  have he : (↑((q : ℝ) * ((Ω + (k : ℝ) * (4 * Real.pi)) / 2)) : ℂ) * Complex.I =
      (↑((q : ℝ) * (Ω / 2)) : ℂ) * Complex.I + (↑(q * k) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [he, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem unit_lune_real (θ : ℝ) :
    (fluxPhase 1 (2 * (Real.pi - θ))).re = -Real.cos θ := by
  rw [fluxPhase_lune_real]
  simp [chargedLuneKernel, Real.cos_sub, Real.cos_pi, Real.sin_pi]

theorem equal_settings_phase : (fluxPhase 1 (2 * Real.pi)).re = -1 := by
  simpa using unit_lune_real 0

theorem opposite_settings_phase : (fluxPhase 1 0).re = 1 := by
  simpa [Real.cos_pi] using unit_lune_real Real.pi

theorem quarter_angle_phase :
    (fluxPhase 1 (2 * (Real.pi - Real.pi / 4))).re = -Real.sqrt 2 / 2 := by
  rw [unit_lune_real, Real.cos_pi_div_four]
  ring

theorem half_angle_phase :
    (fluxPhase 1 (2 * (Real.pi - Real.pi / 2))).re = 0 := by
  rw [unit_lune_real, Real.cos_pi_div_two, neg_zero]

theorem three_quarter_angle_phase :
    (fluxPhase 1 (2 * (Real.pi - 3 * Real.pi / 4))).re = Real.sqrt 2 / 2 := by
  rw [unit_lune_real, show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring,
    Real.cos_sub, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_four]
  ring

theorem phase_CHSH_witness :
    3 * (fluxPhase 1 (2 * (Real.pi - Real.pi / 4))).re -
      (fluxPhase 1 (2 * (Real.pi - 3 * Real.pi / 4))).re = -2 * Real.sqrt 2 := by
  rw [quarter_angle_phase, three_quarter_angle_phase]
  ring

end HopfBell
