import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic

open MeasureTheory
namespace HopfBell.ScalarTransport
noncomputable section

/-- Scalar horizontal equation induced by the local connection. The inner
product is conjugate-linear in the spinor and linear in its derivative. -/
theorem horizontal_equation (g dg A : ℂ)
    (hu : star g * g = 1) (hh : star g * dg + Complex.I * A = 0) :
    dg = -(Complex.I * A) * g := by
  have hh' : star g * dg = -(Complex.I * A) := by
    linear_combination hh
  calc
    dg = (star g * g) * dg := by rw [hu, one_mul]
    _ = (star g * dg) * g := by ring
    _ = _ := by rw [hh']

def spinorPair (z₀ z₁ v₀ v₁ : ℂ) : ℂ := star z₀ * v₀ + star z₁ * v₁

/-- Derivation of the local scalar equation from the product rule for ψ=g s. -/
theorem horizontal_equation_from_spinor (g dg z₀ z₁ v₀ v₁ A : ℂ)
    (hu : star g * g = 1) (hn : spinorPair z₀ z₁ z₀ z₁ = 1)
    (hA : spinorPair z₀ z₁ v₀ v₁ = Complex.I * A)
    (hh : spinorPair (g*z₀) (g*z₁) (dg*z₀+g*v₀) (dg*z₁+g*v₁) = 0) :
    dg = -(Complex.I * A) * g := by
  apply horizontal_equation g dg A hu
  calc
    _ = (star g * dg) * spinorPair z₀ z₁ z₀ z₁ +
        (star g * g) * spinorPair z₀ z₁ v₀ v₁ := by rw [hu, hn, hA, mul_one, one_mul]
    _ = spinorPair (g*z₀) (g*z₁) (dg*z₀+g*v₀) (dg*z₁+g*v₁) := by
      unfold spinorPair
      simp only [star_mul]
      ring
    _ = 0 := hh

/-- The transition multiplier for transport in one trivialization. -/
def scalarTransport (A : ℝ → ℝ) (a b : ℝ) : ℂ :=
  Complex.exp ((↑(-(∫ t in a..b, A t)) : ℂ) * Complex.I)

theorem scalarTransport_refl (A : ℝ → ℝ) (a : ℝ) :
    scalarTransport A a a = 1 := by simp [scalarTransport]

theorem scalarTransport_reverse (A : ℝ → ℝ) (a b : ℝ) :
    scalarTransport A b a = (scalarTransport A a b)⁻¹ := by
  unfold scalarTransport
  rw [← Complex.exp_neg, intervalIntegral.integral_symm, neg_neg]
  push_cast
  ring_nf

theorem scalarTransport_comp (A : ℝ → ℝ) (a b c : ℝ)
    (hab : IntervalIntegrable A volume a b) (hbc : IntervalIntegrable A volume b c) :
    scalarTransport A a b * scalarTransport A b c = scalarTransport A a c := by
  unfold scalarTransport
  rw [← Complex.exp_add, ← intervalIntegral.integral_add_adjacent_intervals hab hbc]
  push_cast
  ring_nf

/-- Opposite exponent and transport endpoint have equal real parts. -/
theorem inverse_phase_real (x : ℝ) :
    (Complex.exp ((↑(-x) : ℂ) * Complex.I)).re =
    (Complex.exp ((↑x : ℂ) * Complex.I)).re := by
  simp [Complex.exp_re]

/-- A chart gauge whose derivative contributes endpoint increment δ changes
the scalar transition by the inverse phase of δ. The integral equality is
explicit here, with FTC proved in `scalarTransport_gauge` below. -/
theorem scalarTransport_gauge_integral (A B : ℝ → ℝ) (a b δ : ℝ)
    (h : (∫ t in a..b, B t) = (∫ t in a..b, A t) + δ) :
    scalarTransport B a b =
      scalarTransport A a b * Complex.exp ((↑(-δ) : ℂ) * Complex.I) := by
  unfold scalarTransport
  rw [h, ← Complex.exp_add]
  push_cast
  ring_nf

theorem scalarTransport_gauge_winding (A B : ℝ → ℝ) (a b : ℝ) (k : ℤ)
    (h : (∫ t in a..b, B t) = (∫ t in a..b, A t) + (k : ℝ) * (2 * Real.pi)) :
    scalarTransport B a b = scalarTransport A a b := by
  rw [scalarTransport_gauge_integral A B a b _ h]
  have hk : (↑(-((k : ℝ) * (2 * Real.pi))) : ℂ) * Complex.I =
      (↑(-k) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
  rw [hk, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem scalarTransport_gauge (A α α' : ℝ → ℝ) (a b : ℝ)
    (hA : IntervalIntegrable A volume a b)
    (hd : ∀ t ∈ Set.uIcc a b, HasDerivAt α (α' t) t)
    (hα : IntervalIntegrable α' volume a b) :
    scalarTransport (fun t => A t + α' t) a b =
      scalarTransport A a b * Complex.exp ((↑(-(α b - α a)) : ℂ) * Complex.I) := by
  apply scalarTransport_gauge_integral
  rw [intervalIntegral.integral_add hA hα, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hα]

theorem scalarTransport_derivative (A : ℝ → ℝ) (hA : Continuous A) (a b : ℝ) :
    HasDerivAt (fun t => scalarTransport A a t)
      ((-(A b : ℂ) * Complex.I) * scalarTransport A a b) b := by
  have hd := intervalIntegral.integral_hasDerivAt_right (hA.intervalIntegrable a b)
      (hA.stronglyMeasurableAtFilter _ _) (hA.continuousAt (x := b))
  have hc := (Complex.ofRealCLM.hasDerivAt.scomp b hd.neg).mul_const Complex.I
  simpa [scalarTransport, mul_comm, Complex.ofRealCLM_apply] using hc.cexp

/-- Uniqueness on the indicated interval by an integrating factor.
This does not assume a global trivialization of the Hopf bundle. -/
theorem scalarTransport_unique (A : ℝ → ℝ) (hA : Continuous A) (a b : ℝ)
    (u : ℝ → ℂ) (hu : ∀ t ∈ Set.uIcc a b,
      HasDerivAt u ((-(A t : ℂ) * Complex.I) * u t) t) : u b = u a * scalarTransport A a b := by
  let f : ℝ → ℂ := fun t => scalarTransport (fun x => -A x) a t
  have hf (t : ℝ) : HasDerivAt f (((A t : ℂ) * Complex.I) * f t) t := by
    simpa [f] using scalarTransport_derivative (fun x => -A x) hA.neg a t
  have hzero (t : ℝ) (ht : t ∈ Set.uIcc a b) :
      HasDerivAt (fun x => u x * f x) ((fun _ : ℝ => (0 : ℂ)) t) t := by
    convert (hu t ht).mul (hf t) using 1 <;> ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hzero
      (intervalIntegrable_const (c := (0 : ℂ)))
  simp only [intervalIntegral.integral_zero] at hFTC
  have hconst : u b * f b = u a * f a := sub_eq_zero.mp hFTC.symm
  have hfa : f a = 1 := scalarTransport_refl _ _
  rw [hfa, mul_one] at hconst
  have hmul : f b * scalarTransport A a b = 1 := by
    unfold f scalarTransport
    rw [intervalIntegral.integral_neg, neg_neg, ← Complex.exp_add]
    push_cast
    convert Complex.exp_zero using 1
    ring
  calc
    u b = u b * (f b * scalarTransport A a b) := by rw [hmul, mul_one]
    _ = u a * scalarTransport A a b := by rw [← mul_assoc, hconst]

end
end HopfBell.ScalarTransport
