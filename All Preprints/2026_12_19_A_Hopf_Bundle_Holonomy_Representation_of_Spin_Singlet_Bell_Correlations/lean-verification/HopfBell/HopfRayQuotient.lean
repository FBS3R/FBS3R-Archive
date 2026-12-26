import HopfBell.GlobalHopf

noncomputable section
namespace HopfBell.GlobalHopf
open Topology

def raySetoid : Setoid Spinors where
  r p q := project p = project q
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

abbrev Rays := Quotient raySetoid

def rayProjection : Rays → Directions :=
  Quotient.lift project (fun _ _ h => h)

theorem ray_equivalent_iff (p q : Spinors) :
    (⟦p⟧ : Rays) = ⟦q⟧ ↔ ∃ u : Circle, circleAct u p = q :=
  Quotient.eq.trans (circle_fiber_iff p q)

def rayEquiv : Rays ≃ Directions :=
  Equiv.ofBijective rayProjection ⟨by
    intro x y
    induction x using Quotient.inductionOn with
    | _ p =>
      induction y using Quotient.inductionOn with
      | _ q =>
        intro h
        exact Quotient.sound h, by
    intro n
    obtain ⟨p,hp⟩ := project_surjective n
    exact ⟨⟦p⟧,hp⟩⟩

/-- The orbit quotient of the actual unit-spinor space is the Bloch sphere. -/
def rayHomeomorph : Rays ≃ₜ Directions where
  toEquiv := rayEquiv
  continuous_toFun := isQuotientMap_quotient_mk'.continuous_iff.mpr continuous_project
  continuous_invFun := by
    apply project_quotient.continuous_iff.mpr
    change Continuous (fun p : Spinors => rayEquiv.symm (rayEquiv (Quotient.mk raySetoid p)))
    simp_rw [Equiv.symm_apply_apply]
    exact continuous_quot_mk

theorem rayHomeomorph_mk (p : Spinors) :
    rayHomeomorph (Quotient.mk raySetoid p) = project p := rfl

end HopfBell.GlobalHopf
