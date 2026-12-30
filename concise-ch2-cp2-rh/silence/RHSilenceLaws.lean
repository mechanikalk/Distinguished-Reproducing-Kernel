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

/-- At every joint contact of the new unit, the same two reading
    laws hold. No second choice of an operation is needed. -/
theorem silence_laws (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (perp : ∀ x, (Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t) ∧
      (Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t))
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (unit : ∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b)
    (assoc : ∀ a b c u v, CrossReading Q e f d a b c → CrossReading Q e f d e a u →
      CrossReading Q e f d e c v → CrossReading Q e f d u b v)
    (fu : Contact.A Q f u) (uu : Q u u) (l : X) (le : Q l e) (lu : Q l u) :
    (∀ k a b, Q k e → CrossReading Q e u k e a b → CrossReading Q e u l e a b) ∧
    (∀ a b z i j, CrossReading Q e u l a b z → CrossReading Q e u l e a i →
      CrossReading Q e u l e z j → CrossReading Q e u l i b j) := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have go {k a b c} (ke : Q k e) (h : CrossReading Q e u k a b c) :=
    silence_transfer r ee perp probe de df unit ke
      (silence_replace sym norm uu (local_incidence fu) (sym _ _ df) h)
  have back {a b c} (h : CrossReading Q e f d a b c) :=
    silence_reverse r zero ee perp probe join both de df unit fu uu le lu h
  exact ⟨fun _ _ _ ke h => back (go ke h),fun a b z i j h p q =>
    back (assoc a b z i j (go le h) (go le p) (go le q))⟩

/-- In the recovered frame the geometrically defined silent
    direction is unchanged, including its separating property. -/
theorem silence_frame (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (perp : ∀ x, (Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t) ∧
      (Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t))
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (de : Q d e) (df : Q d f)
    (unit : ∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b)
    (assoc : ∀ a b c u v, CrossReading Q e f d a b c → CrossReading Q e f d e a u →
      CrossReading Q e f d e c v → CrossReading Q e f d u b v)
    (comm : hs_pair_order Q) :
    ∃ u, Q u u ∧ (∀ b, Contact.A Q u b → ¬ Q e b) ∧
    (∀ i j, Contact.Agree Q e i j → Contact.Agree Q u i j → Contact.Row Q i j) ∧
    ∀ l, Q l e → Q l u →
    (∀ k a b, Q k e → CrossReading Q e u k e a b → CrossReading Q e u l e a b) ∧
    (∀ a b z i j, CrossReading Q e u l a b z → CrossReading Q e u l e a i →
      CrossReading Q e u l e z j → CrossReading Q e u l i b j) := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have both := silence_rows r zero ee probe perp de df unit assoc
  obtain ⟨u,fu,uu⟩ := silence_second r zero ee perp probe join both de df unit assoc comm
  have dir := echo_line sym norm (sym _ _ df) fu uu
  exact ⟨u,uu,fun b ub => (perp e).1.mp (.inl am_refl) b ((dir b).mpr ub),
    fun i j first second => both i j first (fun t ft => second t ((dir t).mp ft)),
    silence_laws r zero ee perp probe join both de df unit assoc fu uu⟩

#print axioms silence_laws
#print axioms silence_frame
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
