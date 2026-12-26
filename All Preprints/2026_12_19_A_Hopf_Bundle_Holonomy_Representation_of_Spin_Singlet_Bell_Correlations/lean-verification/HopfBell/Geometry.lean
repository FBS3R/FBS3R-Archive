import Mathlib

noncomputable section

/-! Real-coordinate geometry of the manuscript's Hopf map.
This file does NOT identify the coordinate flux with parallel-transport holonomy
on a globally constructed principal bundle. That geometric bridge is outstanding.
-/
namespace HopfBell.Geometry

/-- `z₁ = a + ib`, `z₂ = c + id`; the Pauli/Bloch coordinates. -/
def hopfX (a b c d : ℝ) : ℝ := 2 * (a*c + b*d)
def hopfY (a b c d : ℝ) : ℝ := 2 * (a*d - b*c)
def hopfZ (a b c d : ℝ) : ℝ := a^2 + b^2 - c^2 - d^2

theorem hopf_norm_identity (a b c d : ℝ) :
    hopfX a b c d ^ 2 + hopfY a b c d ^ 2 + hopfZ a b c d ^ 2 =
      (a^2 + b^2 + c^2 + d^2)^2 := by
  unfold hopfX hopfY hopfZ
  ring

theorem hopf_maps_unit_sphere (a b c d : ℝ)
    (h : a^2 + b^2 + c^2 + d^2 = 1) :
    hopfX a b c d ^ 2 + hopfY a b c d ^ 2 + hopfZ a b c d ^ 2 = 1 := by
  rw [hopf_norm_identity, h]; norm_num

/-- Multiplication of both spinor entries by the same unit complex number. -/
theorem hopf_phase_invariant (a b c d u v : ℝ) (huv : u^2 + v^2 = 1) :
    hopfX (u*a-v*b) (v*a+u*b) (u*c-v*d) (v*c+u*d) = hopfX a b c d ∧
    hopfY (u*a-v*b) (v*a+u*b) (u*c-v*d) (v*c+u*d) = hopfY a b c d ∧
    hopfZ (u*a-v*b) (v*a+u*b) (u*c-v*d) (v*c+u*d) = hopfZ a b c d := by
  unfold hopfX hopfY hopfZ
  constructor
  · calc
      _ = (u^2+v^2) * (2*(a*c+b*d)) := by ring
      _ = _ := by rw [huv]; ring
  constructor
  · calc
      _ = (u^2+v^2) * (2*(a*d-b*c)) := by ring
      _ = _ := by rw [huv]; ring
  · calc
      _ = (u^2+v^2) * (a^2+b^2-c^2-d^2) := by ring
      _ = _ := by rw [huv]; ring

/-- The northern-chart spinor is normalized. -/
theorem section_normalized (t p : ℝ) :
    Real.cos (t/2)^2 + (0:ℝ)^2 +
      (Real.cos p * Real.sin (t/2))^2 +
      (Real.sin p * Real.sin (t/2))^2 = 1 := by
  have hp := Real.sin_sq_add_cos_sq p
  have ht := Real.sin_sq_add_cos_sq (t/2)
  calc
    _ = Real.cos (t/2)^2 + (Real.sin p^2 + Real.cos p^2) * Real.sin (t/2)^2 := by ring
    _ = 1 := by rw [hp]; nlinarith

/-- The explicit local section projects to the spherical coordinates in the paper. -/
theorem section_projects (t p : ℝ) :
    hopfX (Real.cos (t/2)) 0 (Real.cos p*Real.sin (t/2))
      (Real.sin p*Real.sin (t/2)) = Real.sin t * Real.cos p ∧
    hopfY (Real.cos (t/2)) 0 (Real.cos p*Real.sin (t/2))
      (Real.sin p*Real.sin (t/2)) = Real.sin t * Real.sin p ∧
    hopfZ (Real.cos (t/2)) 0 (Real.cos p*Real.sin (t/2))
      (Real.sin p*Real.sin (t/2)) = Real.cos t := by
  have hs : Real.sin t = 2 * Real.sin (t/2) * Real.cos (t/2) := by
    simpa only [show (2:ℝ)*(t/2)=t by ring] using Real.sin_two_mul (t/2)
  have hc : Real.cos t = Real.cos (t/2)^2 - Real.sin (t/2)^2 := by
    simpa only [show (2:ℝ)*(t/2)=t by ring] using Real.cos_two_mul' (t/2)
  have hp := Real.sin_sq_add_cos_sq p
  unfold hopfX hopfY hopfZ
  rw [hs, hc]
  constructor
  · ring
  constructor
  · ring
  · calc
      _ = Real.cos (t/2)^2 - (Real.sin p^2 + Real.cos p^2)*Real.sin (t/2)^2 := by ring
      _ = _ := by rw [hp]; ring

end HopfBell.Geometry

namespace HopfBell.Geometry
open MeasureTheory
open scoped Interval

/-- Northern-chart Berry connection's azimuthal coefficient. -/
def berryCoefficient (t : ℝ) : ℝ := (1 - Real.cos t) / 2
/-- Coefficient of dθ∧dφ in the curvature. -/
def curvatureCoefficient (t : ℝ) : ℝ := Real.sin t / 2

theorem berry_derivative (t : ℝ) :
    HasDerivAt berryCoefficient (curvatureCoefficient t) t := by
  convert ((hasDerivAt_const t (1:ℝ)).sub (Real.hasDerivAt_cos t)).div_const 2 using 1 <;>
    simp [berryCoefficient, curvatureCoefficient]

/-- Imaginary part of the Hermitian product ψ†v, the real Berry one-form. -/
def berryForm (a b c d va vb vc vd : ℝ) : ℝ :=
  a*vb - b*va + c*vd - d*vc

/-- Product-rule identity for a varying complex gauge factor. -/
theorem berry_gauge_identity (a b c d va vb vc vd u v du dv : ℝ) :
    berryForm (u*a-v*b) (v*a+u*b) (u*c-v*d) (v*c+u*d)
      (u*va-v*vb+du*a-dv*b) (v*va+u*vb+dv*a+du*b)
      (u*vc-v*vd+du*c-dv*d) (v*vc+u*vd+dv*c+du*d) =
    (u^2+v^2)*berryForm a b c d va vb vc vd +
      (u*dv-v*du)*(a^2+b^2+c^2+d^2) := by
  unfold berryForm
  ring

/-- On unit spinors and unit gauge factors, A changes by the phase differential. -/
theorem berry_gauge_unit (a b c d va vb vc vd u v du dv : ℝ)
    (hψ : a^2+b^2+c^2+d^2 = 1) (hg : u^2+v^2 = 1) :
    berryForm (u*a-v*b) (v*a+u*b) (u*c-v*d) (v*c+u*d)
      (u*va-v*vb+du*a-dv*b) (v*va+u*vb+dv*a+du*b)
      (u*vc-v*vd+du*c-dv*d) (v*vc+u*vd+dv*c+du*d) =
    berryForm a b c d va vb vc vd + (u*dv-v*du) := by
  rw [berry_gauge_identity, hψ, hg]
  ring

/-- The nonconstant components of the local section have the φ tangent
used in `berry_on_phi`. -/
theorem section_phi_derivatives (t p : ℝ) :
    HasDerivAt (fun q : ℝ => Real.cos q * Real.sin (t/2))
      (-Real.sin p * Real.sin (t/2)) p ∧
    HasDerivAt (fun q : ℝ => Real.sin q * Real.sin (t/2))
      (Real.cos p * Real.sin (t/2)) p := by
  exact ⟨(Real.hasDerivAt_cos p).mul_const _, (Real.hasDerivAt_sin p).mul_const _⟩

/-- The θ tangents used in `berry_on_theta` are genuine derivatives. -/
theorem section_theta_derivatives (t p : ℝ) :
    HasDerivAt (fun s : ℝ => Real.cos (s/2)) (-Real.sin (t/2)/2) t ∧
    HasDerivAt (fun s : ℝ => Real.cos p * Real.sin (s/2))
      (Real.cos p * Real.cos (t/2)/2) t ∧
    HasDerivAt (fun s : ℝ => Real.sin p * Real.sin (s/2))
      (Real.sin p * Real.cos (t/2)/2) t := by
  have hs : HasDerivAt (fun s : ℝ => Real.sin (s/2)) (Real.cos (t/2)/2) t := by
    convert ((hasDerivAt_id t).div_const 2).sin using 1 <;> simp only [id_eq] <;> ring
  constructor
  · convert ((hasDerivAt_id t).div_const 2).cos using 1 <;> simp only [id_eq] <;> ring
  constructor
  · convert hs.const_mul (Real.cos p) using 1 <;> ring
  · convert hs.const_mul (Real.sin p) using 1 <;> ring

/-- Evaluate the Berry one-form on the φ derivative of the explicit section. -/
theorem berry_on_phi (t p : ℝ) :
    berryForm (Real.cos (t/2)) 0
      (Real.cos p * Real.sin (t/2)) (Real.sin p * Real.sin (t/2))
      0 0 (-Real.sin p * Real.sin (t/2)) (Real.cos p * Real.sin (t/2)) =
      berryCoefficient t := by
  have hp := Real.sin_sq_add_cos_sq p
  have ht := Real.sin_sq_add_cos_sq (t/2)
  have hc : Real.cos t = Real.cos (t/2)^2 - Real.sin (t/2)^2 := by
    simpa only [show (2:ℝ)*(t/2)=t by ring] using Real.cos_two_mul' (t/2)
  unfold berryForm berryCoefficient
  calc
    _ = (Real.sin p^2 + Real.cos p^2)*Real.sin (t/2)^2 := by ring
    _ = _ := by rw [hp, hc]; nlinarith

/-- Evaluate the same form on the θ derivative of the explicit section. -/
theorem berry_on_theta (t p : ℝ) :
    berryForm (Real.cos (t/2)) 0
      (Real.cos p * Real.sin (t/2)) (Real.sin p * Real.sin (t/2))
      (-Real.sin (t/2)/2) 0 (Real.cos p * Real.cos (t/2)/2)
      (Real.sin p * Real.cos (t/2)/2) = 0 := by
  unfold berryForm
  ring

/-- Coordinate-domain flux integral, not a claimed global manifold integral. -/
def luneFlux (width : ℝ) : ℝ :=
    ∫ _p in (0:ℝ)..width, ∫ t in (0:ℝ)..Real.pi, curvatureCoefficient t

theorem polar_curvature_integral :
    (∫ t in (0:ℝ)..Real.pi, curvatureCoefficient t) = 1 := by
  simp [curvatureCoefficient, intervalIntegral.integral_div, integral_sin]

theorem lune_flux (width : ℝ) : luneFlux width = width := by
  simp [luneFlux, polar_curvature_integral]

/-- The area density sin θ on the lune parameter rectangle. -/
def luneArea (width : ℝ) : ℝ :=
    ∫ _p in (0:ℝ)..width, ∫ t in (0:ℝ)..Real.pi, Real.sin t

theorem lune_area (width : ℝ) : luneArea width = 2 * width := by
  simp [luneArea, integral_sin]
  ring

theorem bell_lune_area (theta : ℝ) :
    luneArea (Real.pi - theta) = 2 * (Real.pi - theta) := lune_area _

theorem full_sphere_coordinate_flux : luneFlux (2 * Real.pi) = 2 * Real.pi :=
  lune_flux _

theorem normalized_coordinate_flux : luneFlux (2 * Real.pi) / (2 * Real.pi) = 1 := by
  rw [lune_flux]
  exact div_self (mul_ne_zero (by norm_num) Real.pi_ne_zero)

/-- Algebraic exponential of the proved flux; NOT yet certified parallel transport. -/
def fluxPhase (width : ℝ) : ℂ := Complex.exp (Complex.I * (luneFlux width : ℂ))

theorem bell_flux_phase_real (theta : ℝ) :
    (fluxPhase (Real.pi - theta)).re = -Real.cos theta := by
  simp [fluxPhase, lune_flux, Complex.exp_re, Real.cos_sub, Real.cos_pi, Real.sin_pi]

/-- The oriented boundary integral on a θ–φ parameter rectangle.
The meridians have Aθ=0. The θ=b latitude runs forward in φ and the θ=a
latitude backward. For 0<a<b<π this lies entirely in regular spherical charts. -/
def chartRectangleBoundary (a b width : ℝ) : ℝ :=
    (∫ _t in a..b, (0:ℝ)) +
    (∫ _p in (0:ℝ)..width, berryCoefficient b) +
    (∫ _t in b..a, (0:ℝ)) +
    (∫ _p in width..(0:ℝ), berryCoefficient a)

def chartRectangleFlux (a b width : ℝ) : ℝ :=
    ∫ _p in (0:ℝ)..width, ∫ t in a..b, curvatureCoefficient t

theorem chart_rectangle_boundary_formula (a b width : ℝ) :
    chartRectangleBoundary a b width =
      width * (Real.cos a - Real.cos b) / 2 := by
  simp [chartRectangleBoundary, berryCoefficient]
  ring

theorem chart_rectangle_flux_formula (a b width : ℝ) :
    chartRectangleFlux a b width =
      width * (Real.cos a - Real.cos b) / 2 := by
  simp [chartRectangleFlux, curvatureCoefficient, intervalIntegral.integral_div, integral_sin]
  ring

/-- Exact chart-level Stokes identity, with all four boundary pieces integrated.
This is not the global principal-bundle parallel-transport theorem. -/
theorem chart_rectangle_stokes (a b width : ℝ) :
    chartRectangleBoundary a b width = chartRectangleFlux a b width := by
  rw [chart_rectangle_boundary_formula, chart_rectangle_flux_formula]

/-- Regularized lune boundaries have the expected flux limit as the polar cuts shrink.
The limit is two-sided as an analytic identity, hence also valid for ε→0⁺. -/
theorem regularized_lune_boundary_limit (width : ℝ) :
    Filter.Tendsto (fun e : ℝ => chartRectangleBoundary e (Real.pi-e) width)
      (nhds 0) (nhds (luneFlux width)) := by
  simp_rw [chart_rectangle_boundary_formula]
  rw [lune_flux]
  have h : Continuous (fun e : ℝ => width * (Real.cos e - Real.cos (Real.pi-e)) / 2) := by
    fun_prop
  have h0 : width * (Real.cos (0:ℝ) - Real.cos (Real.pi-0)) / 2 = width := by
    simp
    ring
  simpa only [h0] using h.continuousAt.tendsto (x := (0:ℝ))

/-- Exponentiated actual chart boundary integrals converge to the Bell flux phase. -/
theorem regularized_lune_phase_limit (width : ℝ) :
    Filter.Tendsto
      (fun e : ℝ => Complex.exp (Complex.I *
        (chartRectangleBoundary e (Real.pi-e) width : ℂ)))
      (nhds 0) (nhds (fluxPhase width)) := by
  have h : Continuous (fun x : ℝ => Complex.exp (Complex.I * (x : ℂ))) := by
    fun_prop
  exact h.continuousAt.tendsto.comp (regularized_lune_boundary_limit width)

/-- The regularized chart loop integrals recover the singlet kernel in the limit. -/
theorem regularized_bell_kernel_limit (theta : ℝ) :
    Filter.Tendsto
      (fun e : ℝ => (Complex.exp (Complex.I *
        (chartRectangleBoundary e (Real.pi-e) (Real.pi-theta) : ℂ))).re)
      (nhds 0) (nhds (-Real.cos theta)) := by
  rw [← bell_flux_phase_real theta]
  exact Complex.continuous_re.continuousAt.tendsto.comp
    (regularized_lune_phase_limit (Real.pi-theta))

end HopfBell.Geometry
