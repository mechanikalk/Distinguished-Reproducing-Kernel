import RHRepeatTest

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

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}


/-- A positive test in one order supplies a test in the other
    order by transporting contact across its partner. -/
theorem repeat_reverse (sym : ∀ x y, Q x y → Q y x)
    (pair : sc_pair Q H G) (yi : H y i) (ix : Q i x)
    (read : Contact.Match Q x y e u) (ub : H u b) : Q b e := by
  obtain ⟨j,jx⟩ := pair.2.1.2.1 x
  obtain ⟨k,ke⟩ := pair.2.1.2.1 e
  have inv := repeat_paired.mpr (rb_shift_back (sc_swap sym pair))
  have jy := sym _ _ ((pair.2.2 yi jx).mpr ix)
  have ku := (read _ _ inv j k jx ke).mp jy
  exact (pair.2.2 ub ke).mp (sym _ _ ku)

/-- No action on u or v is specified by the return rule. Recover
    both actions by matching contacts on the line through e. -/
theorem repeat_legs (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (eu : Contact.A Q e u) (ev : Contact.A Q e v)
    (left : Contact.Match Q x y e u) (right : Contact.Match Q y x e v)
    (hit : ∃ H G i, Contact.Paired Q H G ∧ H y i ∧ Q i x) :
    ∃ H G, sc_pair Q H G ∧ H e u ∧ G v e := by
  obtain ⟨H,G,i,p,yi,ix⟩ := hit
  have pair := repeat_paired.mp p
  obtain ⟨b,ub⟩ := pair.1.1 u
  obtain ⟨c,ec⟩ := pair.2.1.1 e
  obtain ⟨d,ed⟩ := pair.1.1 e
  have be := repeat_reverse sym pair yi ix left ub
  have dv := (right _ _ p i d yi ed).mp ix
  have dc := (pair.2.2 ed ec).mp loop
  have eb := (pair.1.2.2 ub e).mp (frame_direction.mp eu)
  have vc := (pair.2.1.2.2 ec v).mp (total_aligned_flip (frame_direction.mp ev))
  have bRow := ge_touch (total_aligned_flip eb) be loop
  have cRow := ge_touch (total_aligned_flip vc) (sym _ _ dc) (sym _ _ dv)
  obtain ⟨U,p',us⟩ := ge_saturate pair
  obtain ⟨V,p'',vs⟩ := ge_saturate (sc_swap sym p')
  exact ⟨_,_,rb_shift_back (sc_swap sym p''),us _ _ _ ub bRow,vs _ _ _ ec cRow⟩

#print axioms repeat_reverse
#print axioms repeat_legs
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
