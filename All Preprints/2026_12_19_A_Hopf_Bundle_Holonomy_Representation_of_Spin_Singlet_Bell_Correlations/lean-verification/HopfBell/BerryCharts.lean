import HopfBell.Geometry

noncomputable section
namespace HopfBell.BerryCharts
open HopfBell.Geometry

/-- South chart is the north chart multiplied by exp(-i φ). -/
theorem south_transition (t p : ℝ) :
    let a := Real.cos (t/2)
    let c := Real.cos p * Real.sin (t/2)
    let d := Real.sin p * Real.sin (t/2)
    let u := Real.cos p
    let v := -Real.sin p
    u*a-v*0 = Real.cos p*a ∧ v*a+u*0 = -Real.sin p*a ∧
      u*c-v*d = Real.sin (t/2) ∧ v*c+u*d = 0 := by
  dsimp
  have h := Real.sin_sq_add_cos_sq p
  refine ⟨by ring, by ring, ?_, by ring⟩
  calc
    _ = (Real.sin p^2 + Real.cos p^2) * Real.sin (t/2) := by ring
    _ = _ := by rw [h, one_mul]

theorem south_projects (t p : ℝ) :
    let a := Real.cos p * Real.cos (t/2)
    let b := -Real.sin p * Real.cos (t/2)
    let c := Real.sin (t/2)
    hopfX a b c 0 = Real.sin t * Real.cos p ∧
    hopfY a b c 0 = Real.sin t * Real.sin p ∧
    hopfZ a b c 0 = Real.cos t := by
  have hg : Real.cos p^2 + (-Real.sin p)^2 = 1 := by
    nlinarith [Real.sin_sq_add_cos_sq p]
  have hi := hopf_phase_invariant (Real.cos (t/2)) 0
    (Real.cos p * Real.sin (t/2)) (Real.sin p * Real.sin (t/2))
    (Real.cos p) (-Real.sin p) hg
  have ⟨ha,hb,hc,hd⟩ := south_transition t p
  rw [ha,hb,hc,hd] at hi
  exact ⟨hi.1.trans (section_projects t p).1,
    hi.2.1.trans (section_projects t p).2.1,
    hi.2.2.trans (section_projects t p).2.2⟩

def southCoefficient (t : ℝ) := -(1 + Real.cos t) / 2

theorem south_phi_derivatives (t p : ℝ) :
    HasDerivAt (fun q => Real.cos q * Real.cos (t/2))
      (-Real.sin p * Real.cos (t/2)) p ∧
    HasDerivAt (fun q => -Real.sin q * Real.cos (t/2))
      (-Real.cos p * Real.cos (t/2)) p :=
  ⟨(Real.hasDerivAt_cos p).mul_const _, (Real.hasDerivAt_sin p).neg.mul_const _⟩

theorem south_pullback_phi (t p : ℝ) :
    berryForm (Real.cos p * Real.cos (t/2)) (-Real.sin p * Real.cos (t/2))
      (Real.sin (t/2)) 0 (-Real.sin p * Real.cos (t/2))
      (-Real.cos p * Real.cos (t/2)) 0 0 = southCoefficient t := by
  have hp := Real.sin_sq_add_cos_sq p
  have ht := Real.sin_sq_add_cos_sq (t/2)
  have hc : Real.cos t = Real.cos (t/2)^2 - Real.sin (t/2)^2 := by
    simpa only [show (2:ℝ)*(t/2)=t by ring] using Real.cos_two_mul' (t/2)
  calc
    _ = -(Real.sin p^2 + Real.cos p^2) * Real.cos (t/2)^2 := by unfold berryForm; ring
    _ = _ := by rw [hp, southCoefficient, hc]; nlinarith

theorem south_theta_derivatives (t p : ℝ) :
    HasDerivAt (fun s => Real.cos p * Real.cos (s/2))
      (Real.cos p * (-Real.sin (t/2) / 2)) t ∧
    HasDerivAt (fun s => -Real.sin p * Real.cos (s/2))
      (-Real.sin p * (-Real.sin (t/2) / 2)) t ∧
    HasDerivAt (fun s => Real.sin (s/2)) (Real.cos (t/2) / 2) t := by
  have hc := (section_theta_derivatives t p).1
  refine ⟨hc.const_mul _, hc.const_mul _, ?_⟩
  convert ((hasDerivAt_id t).div_const 2).sin using 1 <;> simp only [id_eq] <;> ring

theorem south_pullback_theta (t p : ℝ) :
    berryForm (Real.cos p * Real.cos (t/2)) (-Real.sin p * Real.cos (t/2))
      (Real.sin (t/2)) 0 (Real.cos p * (-Real.sin (t/2) / 2))
      (-Real.sin p * (-Real.sin (t/2) / 2)) (Real.cos (t/2) / 2) 0 = 0 := by
  unfold berryForm; ring

theorem gauge_shift (t : ℝ) : southCoefficient t = berryCoefficient t - 1 := by
  unfold southCoefficient berryCoefficient; ring

theorem transition_phase_derivative (p : ℝ) :
    HasDerivAt Real.cos (-Real.sin p) p ∧
    HasDerivAt (fun q => -Real.sin q) (-Real.cos p) p ∧
    Real.cos p * (-Real.cos p) - (-Real.sin p) * (-Real.sin p) = -1 := by
  refine ⟨Real.hasDerivAt_cos p, (Real.hasDerivAt_sin p).neg, ?_⟩
  nlinarith [Real.sin_sq_add_cos_sq p]

theorem south_curvature (t : ℝ) : HasDerivAt southCoefficient (curvatureCoefficient t) t := by
  simpa only [← gauge_shift] using (berry_derivative t).sub_const 1

/-- Cartesian connection obtained from the complex component (x ± i y)/D
with D = sqrt(2(1 ± z)). Real components contribute no imaginary term.
The positive denominator is nonzero at the corresponding pole. -/
theorem cartesian_pullbacks (x y dx dy D dD r dr : ℝ) (hD : D ≠ 0) :
    berryForm r 0 (x/D) (y/D) dr 0
      ((dx*D-x*dD)/D^2) ((dy*D-y*dD)/D^2) = (x*dy-y*dx)/D^2 ∧
    berryForm (x/D) (-y/D) r 0
      ((dx*D-x*dD)/D^2) ((-dy*D+y*dD)/D^2) dr 0 = -(x*dy-y*dx)/D^2 := by
  constructor <;> unfold berryForm <;> field_simp <;> ring

theorem north_cartesian_regular (x y dx dy : ℝ) :
    ContinuousAt (fun z : ℝ => (x*dy-y*dx)/(2*(1+z))) 1 := by
  exact continuousAt_const.div (continuous_const.mul
    (continuous_const.add continuous_id)).continuousAt (by norm_num)

theorem south_cartesian_regular (x y dx dy : ℝ) :
    ContinuousAt (fun z : ℝ => -(x*dy-y*dx)/(2*(1-z))) (-1) := by
  exact continuousAt_const.div (continuous_const.mul
    (continuous_const.sub continuous_id)).continuousAt (by norm_num)

end HopfBell.BerryCharts
