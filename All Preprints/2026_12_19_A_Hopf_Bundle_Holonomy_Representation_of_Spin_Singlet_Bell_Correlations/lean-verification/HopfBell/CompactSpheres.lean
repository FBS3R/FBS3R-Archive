import HopfBell.GlobalHopf

namespace HopfBell.GlobalHopf
open Set

theorem compact_spinors : CompactSpace Spinors := by
  apply isCompact_iff_compactSpace.mp
  have hc : Continuous (fun p : ℂ × ℂ => Complex.normSq p.1 + Complex.normSq p.2) := by
    simp_rw [← Complex.sq_norm]
    fun_prop
  refine ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)).of_isClosed_subset
    (isClosed_eq hc continuous_const) ?_
  intro p hp
  change Complex.normSq p.1 + Complex.normSq p.2 = 1 at hp
  rw [← Complex.sq_norm, ← Complex.sq_norm] at hp
  change dist p.1 0 ≤ 1 ∧ dist p.2 0 ≤ 1
  rw [dist_zero_right, dist_zero_right]
  constructor <;> nlinarith [norm_nonneg p.1, norm_nonneg p.2, sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖]

theorem compact_directions : CompactSpace Directions := by
  letI : CompactSpace Spinors := compact_spinors
  refine ⟨?_⟩
  have he : project '' (Set.univ : Set Spinors) = (Set.univ : Set Directions) :=
    Set.image_univ.trans project_surjective.range_eq
  rw [← he]
  exact isCompact_univ.image continuous_project

end HopfBell.GlobalHopf
