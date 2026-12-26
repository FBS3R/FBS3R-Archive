import HopfBell.Geometry
import HopfBell.NoSignaling
import HopfBell.Phase
import HopfBell.CHSH

namespace HopfBell

/-- Independently derived matrix expectation equals the real exponential of the
integrated coordinate flux at the prescribed lune width. This does not identify
the exponential with globally defined connection parallel transport. -/
theorem singlet_equals_coordinate_flux (a b : Fin 3 → ℝ)
    (ha : Pauli.dot a a = 1) (hb : Pauli.dot b b = 1) :
    (Matrix.trace (Pauli.density * Pauli.tensor (Pauli.observable a) (Pauli.observable b))).re =
      (Geometry.fluxPhase (Real.pi - Real.arccos (Pauli.dot a b))).re := by
  obtain ⟨hl, hr⟩ := Pauli.dot_bounds a b ha hb
  rw [Pauli.singlet_correlation, Geometry.bell_flux_phase_real, Real.cos_arccos hl hr]
  simp

noncomputable def coordinateFluxKernel (a b : CHSH.Vec3) : ℝ :=
  (Geometry.fluxPhase (Real.pi - Real.arccos (CHSH.dot a b))).re

theorem coordinateFluxKernel_eq_singlet (a b : CHSH.Vec3) (ha : CHSH.unit a) (hb : CHSH.unit b) :
    coordinateFluxKernel a b = CHSH.singlet a b := by
  obtain ⟨hl, hr⟩ := Pauli.dot_bounds a b ha hb
  change -1 ≤ CHSH.dot a b at hl
  change CHSH.dot a b ≤ 1 at hr
  unfold coordinateFluxKernel CHSH.singlet
  rw [Geometry.bell_flux_phase_real, Real.cos_arccos hl hr]

theorem coordinate_flux_CHSH_bound (a a' b b' : CHSH.Vec3)
    (ha : CHSH.unit a) (ha' : CHSH.unit a') (hb : CHSH.unit b) (hb' : CHSH.unit b') :
    |coordinateFluxKernel a b + coordinateFluxKernel a b' +
      coordinateFluxKernel a' b - coordinateFluxKernel a' b'| ≤ 2 * Real.sqrt 2 := by
  rw [coordinateFluxKernel_eq_singlet a b ha hb, coordinateFluxKernel_eq_singlet a b' ha hb',
    coordinateFluxKernel_eq_singlet a' b ha' hb, coordinateFluxKernel_eq_singlet a' b' ha' hb']
  exact CHSH.singlet_tsirelson a a' b b' ha ha' hb hb'

end HopfBell
