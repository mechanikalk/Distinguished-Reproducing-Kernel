import RHRepeatReading
import RHFrameDirection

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


theorem repeat_motion : Contact.Motion Q H ↔ LineMotion Q H := by
  constructor
  · exact fun m => ⟨m.1,m.2.1,fun h k =>
      frame_direction.symm.trans ((m.2.2 h k).trans frame_direction)⟩
  exact fun m => ⟨m.1,m.2.1,fun h k =>
    frame_direction.trans ((m.2.2 h k).trans frame_direction.symm)⟩

theorem repeat_paired : Contact.Paired Q H G ↔ sc_pair Q H G :=
  ⟨fun p => ⟨repeat_motion.mp p.1,repeat_motion.mp p.2.1,p.2.2⟩,
    fun p => ⟨repeat_motion.mpr p.1,repeat_motion.mpr p.2.1,p.2.2⟩⟩

/-- For the two readings taken at e, the cell in the opposite order
    has the same value as the original forward reading. -/
theorem repeat_opposite (comm : hs_pair_order Q)
    (pair : sc_pair Q H G) (eu : H e u) (ve : G v e) :
    Contact.Match Q u e e v := by
  intro A B p i j ui ej
  have move := repeat_paired.mp p
  obtain ⟨b,jb⟩ := pair.1.1 j
  have row := comm pair move eu ui ej jb
  exact (row e).trans (pair.2.2 jb ve).symm

/-- Comparing backwards and forwards recovers the reading at the
    endpoint. Only commutation of the paired actions on rows is used. -/
theorem repeat_read (sym : ∀ x y, Q x y → Q y x) (comm : hs_pair_order Q)
    (pair : sc_pair Q H G) (ve : G v e) (ua : H u a) :
    Contact.Match Q e a v u := by
  intro A B p i j ei vj
  obtain ⟨b,jb⟩ := pair.2.1.1 j
  have row := comm (sc_swap sym pair) (repeat_paired.mp p) ve ei vj jb
  exact (row a).trans ((sc_swap sym pair).2.2 jb ua).symm

#print axioms repeat_motion
#print axioms repeat_paired
#print axioms repeat_opposite
#print axioms repeat_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
