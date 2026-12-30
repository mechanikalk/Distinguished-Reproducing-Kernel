import OPFirstRowWhole

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Above any bound the same input and the same new mark work
    simultaneously for every turn. -/
theorem op_first_row_far (w : rw_marked Q e o f M D P) (hm : rc_count Q e o m) :
    ∃ x p, rc_count Q e o x ∧ Smaller Q e o m x ∧ CountEven Q e o x ∧
      rc_count Q e o p ∧ Smaller Q e o x p ∧ ∀ i, Turn Q e o i → OPFirstRow Q e o i x p := by
  obtain ⟨d,two⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨x,a,n,p,q,hx,mx,dx,xx,ae,hp,xp,hq,pq,_⟩ := op_far w two hm
  obtain ⟨k,hk,dk⟩ := id dx
  exact ⟨x,p,hx,mx,⟨k,hk,(ri_double w two).mp dk⟩,hp.1,xp,
    fun _ hi => (op_first_row_test w hi two hx dx xx ae).mpr ⟨hp,xp,q,hq,pq⟩⟩

/-- The mark can be new without being the whole return, even for
    arbitrarily late inputs and with agreement across all turns. -/
theorem op_first_row_split (w : rw_marked Q e o f M D P) (hm : rc_count Q e o m) :
    ∃ x p, rc_count Q e o x ∧ Smaller Q e o m x ∧ CountEven Q e o x ∧
      rc_count Q e o p ∧ Smaller Q e o x p ∧
      ∀ i, Turn Q e o i → OPFirstRow Q e o i x p ∧ ¬ OPColumnReturn Q e i x p := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨d,two⟩ := plus e e
  obtain ⟨t,three⟩ := plus d e
  obtain ⟨l,four⟩ := plus t e
  obtain ⟨g,five⟩ := plus l e
  obtain ⟨x,a,n,p,q,hx,mx,dx,xx,ae,hp,xp,pl,hq,pq,qx,test⟩ := op_five_far w two three four five hm
  obtain ⟨k,hk,dk⟩ := id dx
  have ne : ¬ SameRow Q q e := by
    obtain ⟨v,ten⟩ := plus g g
    exact (op_five_gap w two three four five ten hx dx xx ae hp xp pl hq pq qx).1
  refine ⟨x,p,hx,mx,⟨k,hk,(ri_double w two).mp dk⟩,hp.1,xp,?_⟩
  intro i hi
  have first := (op_first_row_test w hi two hx dx xx ae).mpr ⟨hp,xp,q,hq,pq⟩
  have hc := count_mul w hx hx xx
  exact ⟨first,fun hit => ne (test.mp ((count_image_prime w (rc_succ hc ae)
    (roc_live w hc ae)).mpr ((op_first_row_whole w hi hx xx ae first).mp hit)))⟩

#print axioms op_first_row_far
#print axioms op_first_row_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
