import HopfBell.Geometry
import HopfBell.Phase
import Mathlib.Analysis.Complex.Circle

noncomputable section

namespace HopfBell.Clutching

/-- The transition factor in the orientation for which the equatorial lift is φ. -/
def transition (q : ℤ) (φ : ℝ) : ℂ :=
  Complex.exp ((↑((q : ℝ) * φ) : ℂ) * Complex.I)

theorem transition_fluxPhase (q : ℤ) (φ : ℝ) :
    transition q φ = fluxPhase q (2 * φ) := by
  unfold transition fluxPhase
  rw [show (2 * φ) / 2 = φ by ring]

theorem transition_norm (q : ℤ) (φ : ℝ) : ‖transition q φ‖ = 1 := by
  simp [transition, Complex.norm_exp]

theorem transition_period (q : ℤ) (φ : ℝ) :
    transition q (φ + 2 * Real.pi) = transition q φ := by
  simp only [transition_fluxPhase]
  rw [show 2 * (φ + 2 * Real.pi) = 2 * φ + (1 : ℝ) * (4 * Real.pi) by ring]
  simpa using fluxPhase_period q 1 (2 * φ)

theorem transition_tensor (p q : ℤ) (φ : ℝ) :
    transition (p + q) φ = transition p φ * transition q φ := by
  unfold transition
  rw [← Complex.exp_add]
  push_cast
  ring

theorem transition_dual (q : ℤ) (φ : ℝ) :
    transition (-q) φ = (transition q φ)⁻¹ := by
  simp [transition, Complex.exp_neg, neg_mul]

/-- Composition of scalar phases for additive solid angles. It is an algebraic
statement, not an assertion that a particular overlapping surface sewn together
represents a given transport loop. -/
theorem fluxPhase_comp (q : ℤ) (Ω₁ Ω₂ : ℝ) :
    fluxPhase q (Ω₁ + Ω₂) = fluxPhase q Ω₁ * fluxPhase q Ω₂ := by
  unfold fluxPhase
  rw [← Complex.exp_add]
  push_cast
  ring

/-- The clutching map is a continuous map of the actual unit circle, not merely
a formula on angular coordinates. -/
def circleTransition (q : ℤ) : C(Circle, Circle) :=
  ⟨fun z => z ^ q, continuous_id.zpow q⟩

theorem circleTransition_param (q : ℤ) (φ : ℝ) :
    (circleTransition q (Circle.exp φ) : ℂ) = transition q φ := by
  change (((Circle.exp φ) ^ q : Circle) : ℂ) = _
  have h := Circle.coeHom.map_zpow' Circle.coe_inv (Circle.exp φ) q
  change (((Circle.exp φ)^q : Circle) : ℂ) = ((Circle.exp φ : Circle) : ℂ)^q at h
  rw [h, Circle.coe_exp, transition, ← Complex.exp_int_mul]
  push_cast
  ring

theorem circleTransition_tensor (p q : ℤ) (z : Circle) :
    circleTransition (p + q) z = circleTransition p z * circleTransition q z :=
  zpow_add z p q

theorem circleTransition_dual (q : ℤ) (z : Circle) :
    circleTransition (-q) z = (circleTransition q z)⁻¹ := zpow_neg z q

/-- North spinor: regular at θ = 0. -/
def northSpinor (θ φ : ℝ) : Fin 2 → ℂ :=
  ![((Real.cos (θ/2) : ℝ) : ℂ), transition 1 φ * ((Real.sin (θ/2) : ℝ) : ℂ)]

/-- South spinor: regular at θ = π. -/
def southSpinor (θ φ : ℝ) : Fin 2 → ℂ :=
  ![transition (-1) φ * ((Real.cos (θ/2) : ℝ) : ℂ), ((Real.sin (θ/2) : ℝ) : ℂ)]

theorem northSpinor_components (θ φ : ℝ) :
    (northSpinor θ φ 0).re = Real.cos (θ/2) ∧
    (northSpinor θ φ 0).im = 0 ∧
    (northSpinor θ φ 1).re = Real.cos φ * Real.sin (θ/2) ∧
    (northSpinor θ φ 1).im = Real.sin φ * Real.sin (θ/2) := by
  simp [northSpinor, transition, Complex.mul_re, Complex.mul_im,
    Complex.exp_re, Complex.exp_im, -Complex.ofReal_cos, -Complex.ofReal_sin]

theorem southSpinor_components (θ φ : ℝ) :
    (southSpinor θ φ 0).re = Real.cos φ * Real.cos (θ/2) ∧
    (southSpinor θ φ 0).im = -Real.sin φ * Real.cos (θ/2) ∧
    (southSpinor θ φ 1).re = Real.sin (θ/2) ∧
    (southSpinor θ φ 1).im = 0 := by
  simp [southSpinor, transition, Complex.mul_re, Complex.mul_im,
    Complex.exp_re, Complex.exp_im, -Complex.ofReal_cos, -Complex.ofReal_sin]

theorem transition_zero (φ : ℝ) : transition 0 φ = 1 := by simp [transition]

/-- The transition is derived from the explicit sections, not merely postulated. -/
theorem sphere_section_overlap (θ φ : ℝ) (i : Fin 2) :
    northSpinor θ φ i = transition 1 φ * southSpinor θ φ i := by
  have h : transition 1 φ * transition (-1) φ = 1 := by
    rw [← transition_tensor]
    norm_num [transition_zero]
  fin_cases i
  · simp [northSpinor, southSpinor, ← mul_assoc, h]
  · simp [northSpinor, southSpinor]

/-- Lift formulation of winding on the standard oriented equator.
The scalar lift is in radians, not turns. -/
def HasLiftWinding (g : ℝ → ℂ) (q : ℤ) : Prop :=
  ∃ L : ℝ → ℝ, Continuous L ∧
    (∀ φ, Complex.exp ((L φ : ℂ) * Complex.I) = g φ) ∧
    L (2 * Real.pi) - L 0 = (q : ℝ) * (2 * Real.pi)

theorem transition_lift_winding (q : ℤ) : HasLiftWinding (transition q) q := by
  refine ⟨fun φ => (q : ℝ) * φ, continuous_const.mul continuous_id, fun _ => rfl, ?_⟩
  ring

private theorem integer_valued_continuous_const (f : ℝ → ℝ) (hf : Continuous f)
    (hi : ∀ x, ∃ n : ℤ, f x = n) (x y : ℝ) : f x = f y := by
  have hnlt : ∀ a b, ¬ f a < f b := by
    intro a b h
    obtain ⟨m, hm⟩ := hi a
    obtain ⟨n, hn⟩ := hi b
    have hmn : m < n := by exact_mod_cast (show (m : ℝ) < (n : ℝ) by linarith)
    have hmn' : m + 1 ≤ n := by omega
    have hmn'' : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hmn'
    obtain ⟨z, hz⟩ := intermediate_value_univ a b hf
      (show (m : ℝ) + 1/2 ∈ Set.Icc (f a) (f b) by
        constructor <;> linarith)
    obtain ⟨k, hk⟩ := hi z
    have h₁ : m < k := by exact_mod_cast (show (m : ℝ) < (k : ℝ) by linarith)
    have h₂ : k < m + 1 := by exact_mod_cast (show (k : ℝ) < (m : ℝ) + 1 by linarith)
    omega
  exact le_antisymm (le_of_not_gt (hnlt y x)) (le_of_not_gt (hnlt x y))

/-- The lift definition gives a unique integer, independent of the lift chosen. -/
theorem lift_winding_unique {g : ℝ → ℂ} {p q : ℤ}
    (hp : HasLiftWinding g p) (hq : HasLiftWinding g q) : p = q := by
  obtain ⟨L, hL, heL, hLp⟩ := hp
  obtain ⟨M, hM, heM, hMq⟩ := hq
  let f : ℝ → ℝ := fun x => (L x - M x) / (2 * Real.pi)
  have hc : Continuous f := (hL.sub hM).div_const _
  have hn : (2 * Real.pi) ≠ 0 := by positivity
  have hi (x : ℝ) : ∃ n : ℤ, f x = n := by
    obtain ⟨n, h⟩ := Complex.exp_eq_exp_iff_exists_int.mp ((heL x).trans (heM x).symm)
    refine ⟨n, (div_eq_iff hn).2 ?_⟩
    have hh := congrArg Complex.im h
    push_cast at hh
    simp [Complex.mul_im, Complex.add_im] at hh
    linarith
  have hh := integer_valued_continuous_const f hc hi (2 * Real.pi) 0
  dsimp [f] at hh
  have hdiff := (div_left_inj' hn).mp hh
  exact_mod_cast (show (p : ℝ) = (q : ℝ) by
    by_contra hne
    have hpq : ((p : ℝ) - (q : ℝ)) * (2 * Real.pi) = 0 := by nlinarith only [hLp, hMq, hdiff]
    exact hn ((mul_eq_zero.mp hpq).resolve_left (sub_ne_zero.mpr hne)))

theorem transition_lift_winding_iff (p q : ℤ) :
    HasLiftWinding (transition p) q ↔ p = q := by
  constructor
  · exact lift_winding_unique (transition_lift_winding p)
  · rintro rfl
    exact transition_lift_winding p

/-- The continuous clutching map has winding q on the positively oriented
standard equator, computed by the lift definition of winding. -/
theorem circleTransition_winding_iff (p q : ℤ) :
    HasLiftWinding (fun φ => (circleTransition p (Circle.exp φ) : ℂ)) q ↔ p = q := by
  simpa only [circleTransition_param] using transition_lift_winding_iff p q

/-- South and north gauges differ by the angular derivative of the lift. -/
def northCoeff (q : ℤ) (θ : ℝ) : ℝ := (q : ℝ) * Geometry.berryCoefficient θ
def southCoeff (q : ℤ) (θ : ℝ) : ℝ := northCoeff q θ - q

/-- The southern coefficient comes from the explicit gauge, with the
azimuthal vector evaluated in real spinor coordinates. -/
theorem south_berry_on_phi (θ φ : ℝ) :
    Geometry.berryForm
      (Real.cos φ * Real.cos (θ/2)) (-Real.sin φ * Real.cos (θ/2))
      (Real.sin (θ/2)) 0
      (-Real.sin φ * Real.cos (θ/2)) (-Real.cos φ * Real.cos (θ/2)) 0 0
      = southCoeff 1 θ := by
  have hc : Real.cos θ = Real.cos (θ/2)^2 - Real.sin (θ/2)^2 := by
    simpa only [show (2:ℝ)*(θ/2)=θ by ring] using Real.cos_two_mul' (θ/2)
  unfold Geometry.berryForm southCoeff northCoeff Geometry.berryCoefficient
  rw [hc]
  push_cast
  calc
    _ = -(Real.sin φ^2 + Real.cos φ^2) * Real.cos (θ/2)^2 := by ring
    _ = _ := by
      rw [Real.sin_sq_add_cos_sq]
      nlinarith [Real.sin_sq_add_cos_sq (θ/2)]

theorem transition_lift_derivative (q : ℤ) (φ : ℝ) :
    HasDerivAt (fun t : ℝ => (q : ℝ) * t) (q : ℝ) φ := by
  simpa using (hasDerivAt_id φ).const_mul (q : ℝ)

theorem gauge_difference (q : ℤ) (θ : ℝ) :
    northCoeff q θ - southCoeff q θ = q := by
  unfold southCoeff
  ring

theorem north_curvature (q : ℤ) (θ : ℝ) :
    HasDerivAt (northCoeff q) ((q : ℝ) * Geometry.curvatureCoefficient θ) θ := by
  exact (Geometry.berry_derivative θ).const_mul (q : ℝ)

theorem south_curvature (q : ℤ) (θ : ℝ) :
    HasDerivAt (southCoeff q) ((q : ℝ) * Geometry.curvatureCoefficient θ) θ := by
  exact (north_curvature q θ).sub_const (q : ℝ)

theorem northCoeff_tensor (p q : ℤ) (θ : ℝ) :
    northCoeff (p + q) θ = northCoeff p θ + northCoeff q θ := by
  simp [northCoeff, add_mul]

theorem southCoeff_tensor (p q : ℤ) (θ : ℝ) :
    southCoeff (p + q) θ = southCoeff p θ + southCoeff q θ := by
  simp only [southCoeff, northCoeff_tensor, Int.cast_add]
  ring

theorem northCoeff_dual (q : ℤ) (θ : ℝ) :
    northCoeff (-q) θ = -northCoeff q θ := by simp [northCoeff, neg_mul]

theorem southCoeff_dual (q : ℤ) (θ : ℝ) :
    southCoeff (-q) θ = -southCoeff q θ := by
  simp only [southCoeff, northCoeff_dual, Int.cast_neg]
  ring

/-- The normalized *coordinate* flux equals the clutching charge. This statement
does not by itself identify a global Chern class in cohomology. -/
theorem coordinate_flux_charge (q : ℤ) :
    ((∫ _φ in (0:ℝ)..(2 * Real.pi),
      ∫ θ in (0:ℝ)..Real.pi, (q : ℝ) * Geometry.curvatureCoefficient θ) /
      (2 * Real.pi)) = q := by
  simp [intervalIntegral.integral_const_mul, Geometry.polar_curvature_integral]
  all_goals field_simp [Real.pi_ne_zero]

/-- Coordinate curvature and the intrinsic (lift-independent) equatorial
winding agree, in the chosen orientation. -/
theorem coordinate_flux_eq_winding (q n : ℤ)
    (h : HasLiftWinding (transition q) n) :
    ((∫ _φ in (0:ℝ)..(2 * Real.pi),
      ∫ θ in (0:ℝ)..Real.pi, (q : ℝ) * Geometry.curvatureCoefficient θ) /
      (2 * Real.pi)) = n := by
  rw [← (transition_lift_winding_iff q n).mp h]
  exact coordinate_flux_charge q

theorem coordinate_flux_eq_circle_winding (q n : ℤ)
    (h : HasLiftWinding (fun φ => (circleTransition q (Circle.exp φ) : ℂ)) n) :
    ((∫ _φ in (0:ℝ)..(2 * Real.pi),
      ∫ θ in (0:ℝ)..Real.pi, (q : ℝ) * Geometry.curvatureCoefficient θ) /
      (2 * Real.pi)) = n :=
  coordinate_flux_eq_winding q n (by simpa only [circleTransition_param] using h)

end HopfBell.Clutching
