import HopfBell.Geometry

namespace HopfBell.Geometry

/-- The ambient Berry form evaluates to one on the vertical generator iψ. -/
theorem berry_vertical_generator (a b c d : ℝ)
    (hu : a^2+b^2+c^2+d^2=1) :
    berryForm a b c d (-b) a (-d) c = 1 := by
  unfold berryForm
  nlinarith [hu]

/-- Equivariance of the globally defined ambient formula under constant
unit phase. This is the abelian principal-connection transformation law. -/
theorem berry_constant_phase_invariant (a b c d va vb vc vd u v : ℝ)
    (hg : u^2+v^2=1) :
    berryForm (u*a-v*b) (v*a+u*b) (u*c-v*d) (v*c+u*d)
      (u*va-v*vb) (v*va+u*vb) (u*vc-v*vd) (v*vc+u*vd) =
      berryForm a b c d va vb vc vd := by
  simpa [hg] using berry_gauge_identity a b c d va vb vc vd u v 0 0

/-- The ambient Berry form decomposes tangents into a horizontal part and
the normalized vertical generator. For tangents to the sphere the radial
condition is preserved by this subtraction. -/
theorem berry_horizontal_split (a b c d va vb vc vd : ℝ)
    (hu : a^2+b^2+c^2+d^2=1)
    (hv : a*va+b*vb+c*vc+d*vd=0) :
    let k := berryForm a b c d va vb vc vd
    let x := va+k*b
    let y := vb-k*a
    let z := vc+k*d
    let w := vd-k*c
    berryForm a b c d x y z w = 0 ∧ a*x+b*y+c*z+d*w=0 := by
  dsimp only
  constructor
  · have hh :
      berryForm a b c d (va+berryForm a b c d va vb vc vd*b)
        (vb-berryForm a b c d va vb vc vd*a)
        (vc+berryForm a b c d va vb vc vd*d)
        (vd-berryForm a b c d va vb vc vd*c) =
      berryForm a b c d va vb vc vd * (1-(a^2+b^2+c^2+d^2)) := by
        unfold berryForm
        ring
    rw [hh, hu, sub_self, mul_zero]
  · linear_combination hv

end HopfBell.Geometry
