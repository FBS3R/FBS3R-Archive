import HopfBell.MeridianTransport

namespace HopfBell.MeridianTransport
open HopfBell.Geometry
noncomputable section

def polarTangent (w t : ℝ) : ℝ × ℝ × ℝ :=
  (Real.cos t * Real.cos w, Real.cos t * Real.sin w, -Real.sin t)

def azimuthTangent (w t : ℝ) : ℝ × ℝ × ℝ :=
  (-Real.sin t * Real.sin w, Real.sin t * Real.cos w, 0)

def cross3 (u v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (u.2.1*v.2.2-u.2.2*v.2.1, u.2.2*v.1-u.1*v.2.2,
    u.1*v.2.1-u.2.1*v.1)

theorem base_polar_derivative (w t : ℝ) : HasDerivAt (base w) (polarTangent w t) t := by
  exact (((Real.hasDerivAt_sin t).mul_const (Real.cos w)).prod
    (((Real.hasDerivAt_sin t).mul_const (Real.sin w)).prod (Real.hasDerivAt_cos t)))

theorem base_azimuth_derivative (w t : ℝ) :
    HasDerivAt (fun φ => base φ t) (azimuthTangent w t) w := by
  unfold base azimuthTangent
  convert (((Real.hasDerivAt_cos w).const_mul (Real.sin t)).prod
    (((Real.hasDerivAt_sin w).const_mul (Real.sin t)).prod
      (hasDerivAt_const w (Real.cos t)))) using 1 <;> simp [mul_comm]

/-- Pullback area density, with the outward-normal sign fixed. -/
theorem oriented_area_jacobian (w t : ℝ) :
    cross3 (polarTangent w t) (azimuthTangent w t) = Real.sin t • base w t := by
  have hw := Real.sin_sq_add_cos_sq w
  unfold cross3 polarTangent azimuthTangent base
  apply Prod.ext
  · dsimp; ring
  apply Prod.ext
  · dsimp; ring
  · dsimp
    calc
      _ = Real.cos t * Real.sin t * (Real.sin w^2 + Real.cos w^2) := by ring
      _ = _ := by rw [hw]; ring

/-- Inside the polar range, the lune chart is one-to-one when both
longitudes are in [0,π]. Pole sides are excluded and collapse separately. -/
theorem chart_interior_injective (w w' t t' : ℝ)
    (hw : w ∈ Set.Icc 0 Real.pi) (hw' : w' ∈ Set.Icc 0 Real.pi)
    (ht : t ∈ Set.Ioo 0 Real.pi) (ht' : t' ∈ Set.Ioo 0 Real.pi)
    (h : base w t = base w' t') : w = w' ∧ t = t' := by
  have hz : Real.cos t = Real.cos t' := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) h
  have he : t = t' := Real.strictAntiOn_cos.injOn ⟨ht.1.le, ht.2.le⟩ ⟨ht'.1.le, ht'.2.le⟩ hz
  subst t'
  have hx : Real.sin t * Real.cos w = Real.sin t * Real.cos w' :=
    congrArg (fun q : ℝ × ℝ × ℝ => q.1) h
  have hcos : Real.cos w = Real.cos w' :=
    mul_left_cancel₀ (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne' hx
  exact ⟨Real.strictAntiOn_cos.injOn hw hw' hcos, rfl⟩

end
end HopfBell.MeridianTransport
