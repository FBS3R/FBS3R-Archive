import HopfBell.CHSH

namespace HopfBell.CHSH

/-- Operator Tsirelson bound in a unital C*-ring. The commutation assumptions
specify separate subsystems; no commutation within either subsystem is used. -/
theorem operator_tsirelson {R : Type*} [NormedRing R] [StarRing R] [CStarRing R]
    [Nontrivial R] (a a' b b' : R)
    (sa : IsSelfAdjoint a) (sa' : IsSelfAdjoint a')
    (sb : IsSelfAdjoint b) (sb' : IsSelfAdjoint b')
    (ha : a*a = 1) (ha' : a'*a' = 1) (hb : b*b = 1) (hb' : b'*b' = 1)
    (hab : Commute a b) (hab' : Commute a b')
    (ha'b : Commute a' b) (ha'b' : Commute a' b') :
    ‖a*(b+b') + a'*(b-b')‖ ≤ 2 * Real.sqrt 2 := by
  let c := a*(b+b') + a'*(b-b')
  have unitNorm (x : R) (sx : IsSelfAdjoint x) (hx : x*x = 1) : ‖x‖ = 1 := by
    have hh := CStarRing.norm_star_mul_self (x := x)
    rw [sx.star_eq, hx, CStarRing.norm_one] at hh
    nlinarith [norm_nonneg x]
  have commNorm (x y : R) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
      ‖x*y-y*x‖ ≤ 2 := by
    have h1 := norm_mul_le x y
    have h2 := norm_mul_le y x
    rw [hx, hy, one_mul] at h1 h2
    linarith [norm_sub_le (x*y) (y*x)]
  have hs : star c = c := by
    unfold c
    simp only [star_add, star_mul, star_sub, sa.star_eq, sa'.star_eq, sb.star_eq, sb'.star_eq]
    rw [add_mul, sub_mul, mul_add, mul_sub, hab.symm.eq, hab'.symm.eq, ha'b.symm.eq, ha'b'.symm.eq]
  have h4 : ‖(4 : R)‖ ≤ 4 := by
    rw [show (4 : R) = 1+1+1+1 by norm_num]
    linarith [norm_add_le (1 : R) 1, norm_add_le ((1 : R)+1) 1,
      norm_add_le ((1 : R)+1+1) 1, CStarRing.norm_one (E := R)]
  have hc : ‖c‖ * ‖c‖ = ‖c^2‖ := by
    simpa [sq, hs] using (CStarRing.norm_star_mul_self (x := c)).symm
  have hw : ‖c‖ * ‖c‖ ≤ 8 := by
    rw [hc, show c^2 = 4 - (a*a'-a'*a)*(b*b'-b'*b) from
      operator_square a a' b b' ha ha' hb hb' hab hab' ha'b ha'b']
    have hna := commNorm a a' (unitNorm a sa ha) (unitNorm a' sa' ha')
    have hnb := commNorm b b' (unitNorm b sb hb) (unitNorm b' sb' hb')
    have hm : ‖(a*a'-a'*a)*(b*b'-b'*b)‖ ≤ 4 :=
      (norm_mul_le _ _).trans (by
        have hn := mul_le_mul hna hnb (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
        norm_num at hn ⊢
        exact hn)
    linarith [norm_sub_le (4 : R) ((a*a'-a'*a)*(b*b'-b'*b))]
  have hsq : (2 * Real.sqrt 2)^2 = (8 : ℝ) := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  exact (sq_le_sq₀ (norm_nonneg c) (by positivity)).mp (by nlinarith)

end HopfBell.CHSH
