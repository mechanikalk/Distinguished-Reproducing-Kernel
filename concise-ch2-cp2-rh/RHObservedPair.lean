import RHBookReturn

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

variable {R : X → X → Prop} {K L U V : X → X → X → Prop}
variable {Z T W : Prop} {B : OnFrame}

/-- Tests on the displayed names, original unit and given tables. No
    instance of the datum or record-writing rule is part of this test. -/
def ObservedPair (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop) : Prop :=
  (∃ o, AxisReturn Q e o K L) ∧ Concise.ContactInput.observe Q e K L ∧ ∃ A, FullReply K A

/-- Recover a comparison on these very tables. The axis supplies the
    frame, literal observation selects its tables, and a single reply
    supplies the condition for all later comparisons. -/
theorem observed_continue (h : ObservedPair Q e K L) : hs_ongoing Q e K L := by
  obtain ⟨⟨o,axis⟩,obs,reply⟩ := h
  obtain ⟨M,frame,all⟩ := axis_frame axis
  obtain ⟨f,D,ls⟩ := ls_frame.mpr ⟨frame,all⟩
  obtain ⟨pin,P,w⟩ := rw_fixed.mp ls
  have sol : rax_solution Q e K L :=
    rax_recover.mpr ⟨⟨o,f,M,D,P,w⟩,(rax_literal w).mp obs⟩
  exact hs_course_continue sol pin ((hs_productive_iff sol pin).mp reply)

theorem observed_pair (h : hs_ongoing Q e K L) : ObservedPair Q e K L := by
  obtain ⟨sol,pin⟩ := hs_shared_recover (hs_ongoing_iff.mp h).1
  obtain ⟨o,f,M,D,P,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have obs := hs_exact_repeat sol Q ((hs_input_faces sol).mp sol) K L
  exact ⟨⟨o,axis_return w pin k l sol⟩,obs.mpr ⟨fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩,
    (h True K L True hs_course_start).2.2.2.2.1⟩

/-- Reading a single stored conjunction suffices, even with no prior
    claim about the validity of the carrier or its tables. -/
theorem observed_read (record : hs_member K L (Z ∧ ObservedPair Q e K L)) :
    Z ∧ hs_ongoing Q e K L := by
  obtain ⟨z,h⟩ := hs_member_read record
  exact ⟨z,observed_continue h⟩

theorem observed_write (live : hs_ongoing Q e K L) (z : Z) :
    hs_member K L (Z ∧ ObservedPair Q e K L) :=
  ((live True K L True hs_course_start).2.2.2.2.2.2.1 _).mp ⟨z,observed_pair live⟩

theorem observed_exact :
    hs_member K L (Z ∧ ObservedPair Q e K L) ↔ Z ∧ hs_ongoing Q e K L :=
  ⟨observed_read,fun h => observed_write h.2 h.1⟩

#print axioms observed_continue
#print axioms observed_pair
#print axioms observed_read
#print axioms observed_write
#print axioms observed_exact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
