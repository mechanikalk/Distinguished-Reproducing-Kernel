import BKMarks

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop}

/-- Inside each new position's span there is a closed family still
    missing that position and containing arbitrarily many fresh marks.
    Fix the smaller family before specifying how many marks. -/
def BKRoom (Q : X → X → Prop) (e o A B : X) (C : X → Prop) (x : X) : Prop :=
  ¬ C x ∧ ∀ y, BUSpan Q e o A B C x y → ¬ C y →
    ∃ H, BUClosed Q e o A B H ∧ (∀ a, C a → H a) ∧
      (∀ a, H a → BUSpan Q e o A B C y a) ∧ ¬ H y ∧
      ∀ k, rc_count Q e o k → ∃ F, BVList Q e o A B k F ∧
        ∀ a b, F a b → H a ∧ ¬ C a

theorem bk_marked (w : rw_marked Q e o f M D P)
    (list : BVList Q e o A B e F) : ∃ x y, F x y := by
  refine list (fun k H => ¬ SameRow Q k o → ∃ x y, H x y)
    (fun _ ko live => (live ko).elim) ?_ (am_one_live w)
  exact fun _ _ _ x y _ _ _ _ _ => ⟨x,y,.inr ⟨am_refl,am_refl⟩⟩

theorem bk_room (w : rw_marked Q e o f M D P)
    (old : BUClosed Q e o A B C) (pt : BULive Q e o A B x) :
    BUFree Q e o A B C x ↔ BKRoom Q e o A B C x := by
  constructor
  · intro free
    refine ⟨free.1,?_⟩
    intro y xy miss
    obtain ⟨z,yz,zero,no⟩ := free.2 y xy miss
    have xz := bu_nested xy yz
    have live := (bu_span w old pt).1 z xz
    exact ⟨_,bu_span w old live,fun _ => bu_old,fun _ => bu_nested yz,no,
      bk_supply w old live (bu_replace free xz zero)⟩
  rintro ⟨miss,lower⟩
  refine ⟨miss,?_⟩
  intro y xy out
  obtain ⟨H,closed,incl,sub,no,all⟩ := lower y xy out
  obtain ⟨G,list,inside⟩ := all e (count_one w)
  obtain ⟨z,v,hit⟩ := bk_marked w list
  obtain ⟨hz,new⟩ := inside z v hit
  exact ⟨z,sub z hz,new,fun zy => no (zy H closed incl hz)⟩

def BKMore (Q : X → X → Prop) (e o A B j : X) : Prop :=
  ∃ C x, BUChain Q e o A B j C ∧ BULive Q e o A B x ∧ BKRoom Q e o A B C x

theorem bk_more (w : rw_marked Q e o f M D P) :
    BUAdvance Q e o A B j ↔ BKMore Q e o A B j := by
  constructor
  · rintro ⟨C,x,path,pt,interval⟩
    have old := (bu_closed w path).2
    exact ⟨C,x,path,pt,(bk_room w old pt).mp ((bu_interval w old pt).mpr interval)⟩
  rintro ⟨C,x,path,pt,room⟩
  have old := (bu_closed w path).2
  exact ⟨C,x,path,pt,(bu_interval w old pt).mp ((bk_room w old pt).mpr room)⟩

#print axioms BKRoom
#print axioms bk_marked
#print axioms bk_room
#print axioms BKMore
#print axioms bk_more
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
