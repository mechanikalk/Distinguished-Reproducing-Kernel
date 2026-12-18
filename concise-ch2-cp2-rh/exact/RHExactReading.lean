import RHExactIncidence
import RHSilenceTransfer

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}


/-- Blank first input. Transfer at the unit is a special case of
    consistency of the two orders of reading. -/
theorem exact_unit (zero : Origin Q o)
    (fe : ∀ i, Contact.A Q f i → ¬ Q e i)
    (quiet : ∀ i, Contact.A Q f i → ∀ j, Contact.A Q e j → ¬ Q i j)
    (law : ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → CrossReading Q e f k u b v → CrossReading Q e f d e z v) :
    ∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b := by
  intro k a b ke h
  have keep := h
  obtain ⟨_,ea,_,t,_,ft,ta,_⟩ := keep
  have row : CrossReading Q e f k o a a :=
    ⟨.inr (fun ⟨j,_,oj⟩ => zero j oj),ea,ea,t,t,ft,ta,
      fun i ei => ⟨fun ti => (quiet t ft i ei ti).elim,fun oi => (zero i oi).elim⟩,
      fun _ _ => Iff.rfl,ta⟩
  exact law k o a a e b ke row (corner_one zero fe) h

/-- At k=d the same comparison gives association. The last output
    is constructed before its value is compared. -/
theorem exact_assoc (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (fill : ∀ a b, Contact.A Q e a → Contact.A Q e b → ∃ c, CrossReading Q e f d a b c)
    (law : ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → CrossReading Q e f k u b v → CrossReading Q e f d e z v) :
    ∀ a b z u v, CrossReading Q e f d a b z → CrossReading Q e f d e a u →
      CrossReading Q e f d e z v → CrossReading Q e f d u b v := by
  intro a b z u v az eu ev
  obtain ⟨w,uw⟩ := fill u b eu.2.2.1 az.2.1
  have wv := diag_unique r both de df (law d a b z u w de az eu uw) ev
  exact corner_name uw am_refl am_refl wv

/-- Conversely the two earlier reading laws give the single rule
    at all k meeting e, including k=e. -/
theorem exact_reading (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o) (ee : Q e e)
    (perp : ∀ x, (Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t) ∧
      (Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t))
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (unit : ∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b)
    (assoc : ∀ a b z u v, CrossReading Q e f d a b z → CrossReading Q e f d e a u →
      CrossReading Q e f d e z v → CrossReading Q e f d u b v) :
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → CrossReading Q e f k u b v → CrossReading Q e f d e z v := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  intro k a b z u v ke az eu uv
  have az' := silence_transfer r ee perp probe de df unit ke az
  have uv' := silence_transfer r ee perp probe de df unit ke uv
  obtain ⟨w,ew⟩ := silence_total sym p zero ee ((perp e).1.mp (.inl am_refl))
    probe join de df e z (.inl am_refl) az.2.2.1
  have wv := diag_unique r both de df (assoc a b z u w az' eu ew) uv'
  exact corner_name ew am_refl am_refl wv

#print axioms exact_unit
#print axioms exact_assoc
#print axioms exact_reading
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
