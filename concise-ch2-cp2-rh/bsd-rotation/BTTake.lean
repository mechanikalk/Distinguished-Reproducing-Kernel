import BWReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f m a s x : X}

/-- Removing a seen row removes exactly one hit, even when several
    names represent that row. Before its visit the selected scan is empty. -/
theorem bt_take (w : rw_marked Q e o f M D P) {H : X → Prop}
    (read : CountRead Q e o H m a s)
    (move : ∀ x y, H x → SameRow Q x y → H y)
    (hit : BQSeen Q e o H m x) :
    ∃ b l, CountRead Q e o (fun t => H t ∧ ¬ SameRow Q t x) m b l ∧ IntrinsicSum Q b e a := by
  obtain ⟨j,r,b,l,left,right,jb⟩ := bqp_partition (U:=fun t => SameRow Q t x)
    w (fun t _ => hs_row_cases w t x) read
  refine ⟨b,l,right,?_⟩
  let single := fun t => H t ∧ SameRow Q t x
  have je : SameRow Q j e := by
    refine (left (fun p i u => CountRead Q e o single p i u ∧
      (Within Q e o x p → SameRow Q i e)) ?_ ?_).2 hit.2.2.1
    · intro p i u po io uo
      refine ⟨count_read_start po io uo,?_⟩
      rintro ⟨d,hd,xd⟩
      exact (hit.2.1 (ro_proper w (roc_nonnegative w hit.1) (roc_nonnegative w hd)
        ((ag_rows w am_refl am_refl po).mp xd)).1).elim
    rintro p t i u k v hp ⟨prev,ih⟩ pt step
    refine ⟨count_read_next hp prev pt step,?_⟩
    intro xt
    rcases step with ⟨⟨_,tx⟩,ik,_⟩|⟨miss,ik,_⟩
    · have io := bqp_empty w prev (fun y seen => by
        obtain ⟨_,_,⟨d,hd,yd⟩,_,yx⟩ := seen
        have yt := am_trans yx (am_rev tx)
        exact read_no_back w ⟨e,count_one w,am_one_live w,pt⟩
          ⟨d,hd,(ag_rows w yt am_refl am_refl).mp yd⟩)
      exact am_rev ((rc_add_zero w io).mp (an_swap w ik))
    have ne : ¬ SameRow Q x t := fun eq => miss ⟨move x t hit.2.2.2 eq,am_rev eq⟩
    exact am_trans (am_rev ik) (ih (bqh_back w pt xt ne))
  exact (ag_rows w am_refl je am_refl).mp (an_swap w jb)

#print axioms bt_take
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
