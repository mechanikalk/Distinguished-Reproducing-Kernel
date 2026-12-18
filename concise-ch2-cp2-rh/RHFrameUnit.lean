import RHFrameSeed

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
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R S : (X × X) → (X × X) → Prop} {T : X → X → Prop}


/-- The same named value survives the simultaneous action on any
    two arguments. The table is read directly from Q and the mark. -/
def FrameUnit (Q : X → X → Prop) (e : X) :=
  ∀ D, pmv_pair Q D D → ∀ x y u v, D x u → D y v →
    ∀ t, ent_kernel Q e x y t ↔ ent_kernel Q e u v t

/-- This table already has unique values before testing return. -/
theorem frame_table (fr : sgl_frame Q e o M) :
    (∀ x y, ∃ t, ent_kernel Q e x y t ∧ ∀ z, ent_kernel Q e x y z → z=t) ∧
    (∀ t, Radial Q e t → ent_kernel Q e e t t) ∧
    (∃ k, Radial Q e k ∧ ∀ x y, Q x y ↔ ent_kernel Q e x y k) ∧
    (∀ x y, ent_kernel Q e x y o ↔ ∀ H J, pmv_pair Q H J → ¬ Chain H Q x y) :=
  ent_normal (ent_marked.mp (sgl_exact.mp fr)).1

theorem frame_value (fr : sgl_frame Q e o M) :
    ent_same Q x y u v ↔ ∀ t, ent_kernel Q e x y t ↔ ent_kernel Q e u v t := by
  constructor
  · intro same t
    exact ⟨fun r => ⟨r.1,fun _ _ p => (same _ _ p).symm.trans (r.2 _ _ p)⟩,
      fun r => ⟨r.1,fun _ _ p => (same _ _ p).trans (r.2 _ _ p)⟩⟩
  intro same
  obtain ⟨t,xy,_⟩ := (frame_table fr).1 x y
  exact fun _ _ p => (xy.2 _ _ p).trans (((same t).mp xy).2 _ _ p).symm

/-- The return requirement follows from exact unit agreement.
    It suffices to compare the output of simultaneous motions.
    The result then holds even for the two different paired actions. -/
theorem frame_unit_iff (acc : FrameAccess Q e) : FrameUnit Q e ↔ FrameProbe Q e := by
  obtain ⟨o,fr⟩ := frame_access_open acc
  constructor
  · intro unit
    exact (frame_row_iff fr).mp (fun D p x u v eu xv =>
      (frame_value fr).mpr (unit D p e x u v eu xv))
  exact fun check D p x y u v xu yv =>
    (frame_value fr).mp (frame_probe_all fr check D D p x y u v xu yv)

theorem frame_paired (acc : FrameAccess Q e) (unit : FrameUnit Q e) :
    ∀ A B, pmv_pair Q A B → ∀ x y u v, A x u → B y v →
      ∀ t, ent_kernel Q e x y t ↔ ent_kernel Q e u v t := by
  obtain ⟨o,fr⟩ := frame_access_open acc
  exact fun A B p x y u v xu yv =>
    (frame_value fr).mp (frame_probe_all fr ((frame_unit_iff acc).mp unit) A B p x y u v xu yv)

theorem frame_unit_datum :
    (∃ e, FrameAccess Q e ∧ FrameUnit Q e) ↔ Concise.ContactInput.datum Q := by
  apply Iff.trans _ frame_seed_iff
  exact ⟨fun ⟨e,a,u⟩ => ⟨e,a,(frame_unit_iff a).mp u⟩,
    fun ⟨e,a,p⟩ => ⟨e,a,(frame_unit_iff a).mpr p⟩⟩

#print axioms FrameUnit
#print axioms frame_table
#print axioms frame_value
#print axioms frame_unit_iff
#print axioms frame_paired
#print axioms frame_unit_datum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
