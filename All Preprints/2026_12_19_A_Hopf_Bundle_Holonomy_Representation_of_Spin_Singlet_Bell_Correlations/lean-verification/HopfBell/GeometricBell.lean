import HopfBell.MainTheorems
import HopfBell.MeridianTransport

namespace HopfBell
open Topology

/-- The measured multiplier of the explicit horizontal lift. Its definition
only reads the first complex coordinate of the lift at the closed endpoint. -/
noncomputable def meridianEndpoint (w : ℝ) : ℂ :=
  ⟨(MeridianTransport.loopLift w (2*Real.pi)).1,
   (MeridianTransport.loopLift w (2*Real.pi)).2.1⟩

theorem meridian_endpoint_inverse_eq_flux (w : ℝ) :
    (meridianEndpoint w)⁻¹ = Geometry.fluxPhase w := by
  exact MeridianTransport.positiveHolonomy_eq_flux w

/-- Singlet expectation equals the real part of the inverse horizontal
endpoint phase of the explicit meridian-loop lift. This fixes the
paper's positive exponential convention, not the sign of horizontal transport. -/
theorem singlet_equals_meridian_endpoint (a b : Fin 3 → ℝ)
    (ha : Pauli.dot a a = 1) (hb : Pauli.dot b b = 1) :
    (Matrix.trace (Pauli.density * Pauli.tensor (Pauli.observable a) (Pauli.observable b))).re =
      ((meridianEndpoint (Real.pi - Real.arccos (Pauli.dot a b)))⁻¹).re := by
  rw [meridian_endpoint_inverse_eq_flux]
  exact singlet_equals_coordinate_flux a b ha hb

theorem meridian_horizontal_real (w : ℝ) :
    (meridianEndpoint w).re = ((meridianEndpoint w)⁻¹).re := by
  change (MeridianTransport.transportMultiplier w).re =
      ((MeridianTransport.transportMultiplier w)⁻¹).re
  rw [MeridianTransport.endpoint_multiplier, Complex.exp_neg, inv_inv, ← Complex.exp_neg]
  simp [Complex.exp_re, Complex.mul_re, Complex.mul_im]

theorem singlet_equals_horizontal_meridian (a b : Fin 3 → ℝ)
    (ha : Pauli.dot a a = 1) (hb : Pauli.dot b b = 1) :
    (Matrix.trace (Pauli.density * Pauli.tensor (Pauli.observable a) (Pauli.observable b))).re =
      (meridianEndpoint (Real.pi - Real.arccos (Pauli.dot a b))).re := by
  rw [meridian_horizontal_real]
  exact singlet_equals_meridian_endpoint a b ha hb

/-- The limit from the regular northern-chart boundary integrals agrees
with the positive phase of the actual pole-crossing horizontal lift. -/
theorem regularized_lune_converges_to_meridian (w : ℝ) :
    Filter.Tendsto
      (fun e : ℝ => Complex.exp (Complex.I *
        (Geometry.chartRectangleBoundary e (Real.pi-e) w : ℂ)))
      (nhds 0) (nhds ((meridianEndpoint w)⁻¹)) := by
  rw [meridian_endpoint_inverse_eq_flux]
  exact Geometry.regularized_lune_phase_limit w

theorem meridian_equal_settings :
    ((meridianEndpoint Real.pi)⁻¹).re = -1 := by
  rw [meridian_endpoint_inverse_eq_flux]
  simpa only [sub_zero, Real.cos_zero] using Geometry.bell_flux_phase_real 0

theorem meridian_opposite_settings :
    ((meridianEndpoint 0)⁻¹).re = 1 := by
  rw [meridian_endpoint_inverse_eq_flux]
  simpa only [sub_self, Real.cos_pi, neg_neg] using Geometry.bell_flux_phase_real Real.pi

/-- Integer powers of the inverse meridian endpoint. The statement concerns
a verified endpoint multiplier; it does not assert tensor bundle construction. -/
theorem meridian_endpoint_power_eq_flux (q : ℤ) (w : ℝ) :
    ((meridianEndpoint w)⁻¹) ^ q = fluxPhase q (2*w) := by
  rw [meridian_endpoint_inverse_eq_flux]
  unfold Geometry.fluxPhase fluxPhase
  rw [Geometry.lune_flux, ← Complex.exp_int_mul, show 2*w/2=w by ring]
  push_cast
  ring

theorem meridian_endpoint_power_rigidity (q : ℤ) :
    (∀ θ : ℝ, 0 ≤ θ → θ ≤ Real.pi →
      ((((meridianEndpoint (Real.pi - θ))⁻¹) ^ q) : ℂ).re = -Real.cos θ) ↔
      q = 1 ∨ q = -1 := by
  simp only [meridian_endpoint_power_eq_flux, fluxPhase_lune_real]
  exact chern_charge_rigidity q

end HopfBell
