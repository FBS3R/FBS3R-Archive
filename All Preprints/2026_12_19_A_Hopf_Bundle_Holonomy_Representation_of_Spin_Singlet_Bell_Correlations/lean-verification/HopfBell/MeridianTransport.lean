import HopfBell.Geometry

noncomputable section
namespace HopfBell.MeridianTransport
open HopfBell.Geometry Set

/-- Two meridians, each parametrized by polar angle; traverse the second backwards. -/
def base (w t : ℝ) : ℝ × ℝ × ℝ :=
  (Real.sin t * Real.cos w, Real.sin t * Real.sin w, Real.cos t)

/-- Return meridian in the gauge that agrees with the outgoing lift at the south pole.
The coordinates are real and imaginary parts of the two spinor entries. -/
def lift (w t : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (Real.cos w * Real.cos (t/2), -Real.sin w * Real.cos (t/2), Real.sin (t/2), 0)

def project (z : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (hopfX z.1 z.2.1 z.2.2.1 z.2.2.2,
   hopfY z.1 z.2.1 z.2.2.1 z.2.2.2,
   hopfZ z.1 z.2.1 z.2.2.1 z.2.2.2)

theorem lift_continuous (w : ℝ) : Continuous (lift w) := by
  unfold lift
  fun_prop

theorem lift_unit (w t : ℝ) :
    (lift w t).1^2 + (lift w t).2.1^2 + (lift w t).2.2.1^2 + (lift w t).2.2.2^2 = 1 := by
  have hw := Real.sin_sq_add_cos_sq w
  have ht := Real.sin_sq_add_cos_sq (t/2)
  calc
    _ = (Real.sin w^2 + Real.cos w^2)*Real.cos (t/2)^2 + Real.sin (t/2)^2 := by unfold lift; ring
    _ = 1 := by rw [hw]; nlinarith

theorem lift_projects (w t : ℝ) : project (lift w t) = base w t := by
  have hs : Real.sin t = 2 * Real.sin (t/2) * Real.cos (t/2) := by
    simpa only [show (2:ℝ)*(t/2)=t by ring] using Real.sin_two_mul (t/2)
  have hc : Real.cos t = Real.cos (t/2)^2 - Real.sin (t/2)^2 := by
    simpa only [show (2:ℝ)*(t/2)=t by ring] using Real.cos_two_mul' (t/2)
  have hw := Real.sin_sq_add_cos_sq w
  unfold project lift base hopfX hopfY hopfZ
  rw [hs, hc]
  apply Prod.ext
  · dsimp; ring
  apply Prod.ext
  · dsimp; ring
  · dsimp
    calc
      _ = (Real.sin w^2+Real.cos w^2)*Real.cos (t/2)^2 - Real.sin (t/2)^2 := by ring
      _ = _ := by rw [hw]; ring

theorem base_north (w : ℝ) : base w 0 = (0,0,1) := by simp [base]
theorem base_south (w : ℝ) : base w Real.pi = (0,0,-1) := by simp [base]
theorem lift_south (w : ℝ) : lift w Real.pi = (0,0,1,0) := by simp [lift, Real.sin_pi_div_two, Real.cos_pi_div_two]
theorem lift_north (w : ℝ) : lift w 0 = (Real.cos w, -Real.sin w, 0, 0) := by simp [lift, Real.sin_pi_div_two, Real.cos_pi_div_two]

def velocity (w t : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (Real.cos w * (-Real.sin (t/2)/2), -Real.sin w * (-Real.sin (t/2)/2),
    Real.cos (t/2)/2, 0)

theorem lift_derivative (w t : ℝ) : HasDerivAt (lift w) (velocity w t) t := by
  have hc := (section_theta_derivatives t w).1
  have hs : HasDerivAt (fun s : ℝ => Real.sin (s/2)) (Real.cos (t/2)/2) t := by
    convert ((hasDerivAt_id t).div_const 2).sin using 1 <;> simp only [id_eq] <;> ring
  exact (hc.const_mul (Real.cos w)).prodMk
    ((hc.const_mul (-Real.sin w)).prodMk (hs.prodMk (hasDerivAt_const t (0:ℝ))))

theorem horizontal (w t : ℝ) :
    berryForm (lift w t).1 (lift w t).2.1 (lift w t).2.2.1 (lift w t).2.2.2
      (velocity w t).1 (velocity w t).2.1 (velocity w t).2.2.1 (velocity w t).2.2.2 = 0 := by
  unfold lift velocity berryForm
  dsimp
  ring

def loop (w t : ℝ) := if t ≤ Real.pi then base 0 t else base w (2*Real.pi-t)
def loopLift (w t : ℝ) := if t ≤ Real.pi then lift 0 t else lift w (2*Real.pi-t)

theorem outgoing_derivative (w t : ℝ) (ht : t < Real.pi) :
    HasDerivAt (loopLift w) (velocity 0 t) t := by
  apply (lift_derivative 0 t).congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds ht] with x hx
  exact if_pos (le_of_lt hx)

theorem return_derivative (w t : ℝ) (ht : Real.pi < t) :
    HasDerivAt (loopLift w) ((-1 : ℝ) • velocity w (2*Real.pi-t)) t := by
  have ha : HasDerivAt (fun x : ℝ => 2*Real.pi-x) (-1) t := by
    simpa using (hasDerivAt_const t (2*Real.pi)).sub (hasDerivAt_id t)
  apply ((lift_derivative w (2*Real.pi-t)).scomp t ha).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with x hx
  exact if_neg (not_le_of_gt hx)

theorem horizontal_reverse (w t : ℝ) :
    let z := lift w t
    let v := (-1 : ℝ) • velocity w t
    berryForm z.1 z.2.1 z.2.2.1 z.2.2.2 v.1 v.2.1 v.2.2.1 v.2.2.2 = 0 := by
  change berryForm _ _ _ _ ((-1:ℝ) * (velocity w t).1)
    ((-1:ℝ) * (velocity w t).2.1) ((-1:ℝ) * (velocity w t).2.2.1)
    ((-1:ℝ) * (velocity w t).2.2.2) = 0
  unfold lift velocity berryForm
  dsimp
  ring

/-- The traversed lift stays on the unit spinor sphere, including at the join. -/
theorem loopLift_unit (w t : ℝ) :
    (loopLift w t).1^2 + (loopLift w t).2.1^2 +
      (loopLift w t).2.2.1^2 + (loopLift w t).2.2.2^2 = 1 := by
  unfold loopLift
  split_ifs <;> apply lift_unit

/-- At every regular parameter the actual traversed lift has a horizontal tangent. -/
theorem loopLift_horizontal (w t : ℝ) (ht : t ≠ Real.pi) :
    ∃ v : ℝ × ℝ × ℝ × ℝ, HasDerivAt (loopLift w) v t ∧
      berryForm (loopLift w t).1 (loopLift w t).2.1
        (loopLift w t).2.2.1 (loopLift w t).2.2.2 v.1 v.2.1 v.2.2.1 v.2.2.2 = 0 := by
  rcases lt_or_gt_of_ne ht with h | h
  · exact ⟨_, outgoing_derivative w t h, by
      simpa only [loopLift, if_pos h.le] using horizontal 0 t⟩
  · exact ⟨_, return_derivative w t h, by
      simpa only [loopLift, if_neg (not_le_of_gt h)] using horizontal_reverse w (2*Real.pi-t)⟩

theorem loop_projects (w t : ℝ) : project (loopLift w t) = loop w t := by
  unfold loopLift loop
  split_ifs <;> apply lift_projects

theorem loop_closed (w : ℝ) : loop w (2*Real.pi) = loop w 0 := by
  have hp := Real.pi_pos
  simp [loop, show ¬ 2*Real.pi ≤ Real.pi by linarith, show (0:ℝ) ≤ Real.pi by linarith, base_north]

theorem loopLift_continuous (w : ℝ) : Continuous (loopLift w) := by
  unfold loopLift
  apply Continuous.if_le
  · exact lift_continuous 0
  · exact (lift_continuous w).comp (by fun_prop)
  · fun_prop
  · fun_prop
  · intro t h
    change t = Real.pi at h
    simp [h, show 2*Real.pi-Real.pi=Real.pi by ring, lift_south]

theorem loop_continuous (w : ℝ) : Continuous (loop w) := by
  have hp : Continuous project := by
    unfold project hopfX hopfY hopfZ
    fun_prop
  have h := hp.comp (loopLift_continuous w)
  convert h using 1
  funext t
  exact (loop_projects w t).symm

theorem loopLift_endpoints (w : ℝ) :
    loopLift w 0 = (1,0,0,0) ∧ loopLift w (2*Real.pi) = (Real.cos w,-Real.sin w,0,0) := by
  have hp := Real.pi_pos
  simp [loopLift, show ¬ 2*Real.pi ≤ Real.pi by linarith, show (0:ℝ) ≤ Real.pi by linarith, lift_north]

/-- The multiplier under actual horizontal transport, extracted from the lifted
endpoint relative to the initial spinor (1,0). -/
def transportMultiplier (w : ℝ) : ℂ :=
  ⟨(loopLift w (2*Real.pi)).1,(loopLift w (2*Real.pi)).2.1⟩

/-- Positive curvature convention: inverse of the horizontal endpoint multiplier. -/
def positiveHolonomy (w : ℝ) : ℂ := (transportMultiplier w)⁻¹

theorem endpoint_multiplier :
    ∀ w : ℝ, transportMultiplier w = Complex.exp (-(Complex.I * (w : ℂ))) := by
  intro w
  unfold transportMultiplier
  rw [(loopLift_endpoints w).2]
  apply Complex.ext <;> simp [Complex.exp_re, Complex.exp_im, Complex.mul_re, Complex.mul_im]

theorem positive_phase_flux (w : ℝ) :
    (Complex.exp (-(Complex.I * (w : ℂ))))⁻¹ = fluxPhase w := by
  rw [Complex.exp_neg, inv_inv]
  simp [fluxPhase, lune_flux]

theorem positive_phase_bell (θ : ℝ) :
    ((Complex.exp (-(Complex.I * ((Real.pi-θ : ℝ) : ℂ))))⁻¹).re = -Real.cos θ := by
  rw [positive_phase_flux]
  exact bell_flux_phase_real θ

theorem positiveHolonomy_eq_flux (w : ℝ) : positiveHolonomy w = fluxPhase w := by
  unfold positiveHolonomy
  rw [endpoint_multiplier, positive_phase_flux]

theorem positiveHolonomy_bell (θ : ℝ) :
    (positiveHolonomy (Real.pi-θ)).re = -Real.cos θ := by
  rw [positiveHolonomy_eq_flux]
  exact bell_flux_phase_real θ

end HopfBell.MeridianTransport
