import RHContactSlide
import RHContactColumn
import RHContactMotion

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


/-- The computed first table and the original second table are
    the actual solution. Neither table is replaced merely by one
    having the same contact relation. -/
theorem contact_identify {U' : X → X → X → Prop}
    (fixed : ∀ x y z, RecoverSecond L x y z ↔ L x y z)
    (single : ∀ {x y u v}, L x y u → L x y v → SameRow (Links L) u v)
    (unit : hs_unit L e) (loop : Links L e e)
    (s : rax_solution (Links L) e K U') :
    rax_solution (Links L) e (RecoverFirst L) L := by
  have read (k x y : X) :
      Contact.Agree (Links L) k x y ↔ Contact.Agree (Links L) k x y := Iff.rfl
  have any {i} (u : hs_unit L i) :=
    calibration_return s read (calibration_row.mpr (am_rev (contact_name fixed single unit loop u)))
  apply hs_replace_tables s
  · intro x y z
    exact ⟨fun ⟨_,u,h⟩ => ((any u).1 x y z).mp h,fun h =>
      ⟨e,unit,((any unit).1 x y z).mpr h⟩⟩
  intro x y z
  apply (fixed x y z).symm.trans
  exact ⟨fun ⟨_,u,h⟩ => ((any u).2 x y z).mp h,fun h =>
    ⟨e,unit,((any unit).2 x y z).mpr h⟩⟩

/-- The target of a local change only has to be silent on the other
    reading. The change need carry just the displayed contact in
    common order. The remaining contacts and the target axis follow. -/
theorem contact_place (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (place : ∀ x, Q x e → ∃ U V a i, ContactTransport Q U V ∧
      U x a ∧ U e i ∧ Q a i ∧ ∀ t, Contact.A Q f t → ¬ Q a t) :
    ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a := by
  intro x xe
  obtain ⟨U,V,a,i,tr,xa,ei,ai,quiet⟩ := place x xe
  have off : ¬ ∀ y, Contact.A Q e y := fun all =>
    rot.2 f e fe e (frame_direction.mp (all f)) loop
  exact ⟨a,U,contact_bridge sym loop off run tr xe xa ei ai,xa,(cover a).resolve_left
    (fun ⟨t,ft,at'⟩ => quiet t (frame_direction.mpr (rw_align ft)) at')⟩

/-- The unit column suffices for the existence part of the
    reconstruction. Its entries can be multivalued within a row. -/
theorem contact_output (fixed : ∀ x y z, RecoverSecond L x y z ↔ L x y z)
    (single : ∀ {x y u v}, L x y u → L x y v → SameRow (Links L) u v)
    (unit : hs_unit L e) (loop : Links L e e)
    (rot : hs_perp_motion (Links L) R) (fe : R f e) (run : Contact.Reproduce (Links L) e)
    (both : ∀ x y, Contact.Agree (Links L) e x y → Contact.Agree (Links L) f x y → Contact.Row (Links L) x y)
    (column : ∀ x, ∃ z, L x e z)
    (place : ∀ x, Links L x e → ∃ U V a i, ContactTransport (Links L) U V ∧
      U x a ∧ U e i ∧ Links L a i ∧ ∀ t, Contact.A (Links L) f t → ¬ Links L a t) :
    rax_solution (Links L) e (RecoverFirst L) L := by
  obtain ⟨o,zero⟩ := contact_blank fixed single rot loop
  have data (x : X) : ∃ a, Aligned (Links L) e a ∧ Same (Links L) e x a := by
    obtain ⟨_,entry⟩ := column x
    exact contact_project fixed single unit loop rot fe run both entry
  have cover := contact_cover contact_sym loop zero rot fe run both data
  have turn := contact_place contact_sym loop rot fe run cover place
  obtain ⟨_,h⟩ := column e
  obtain ⟨_,ui,read⟩ := (fixed _ _ _).mpr h
  obtain ⟨_,_,s⟩ := contact_solution contact_sym loop zero rot fe run cover turn
    (contact_name fixed single unit loop ui) read
  exact contact_identify fixed single unit loop s

#print axioms contact_identify
#print axioms contact_place
#print axioms contact_output
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
