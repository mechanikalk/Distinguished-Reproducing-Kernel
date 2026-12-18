import RHSilenceSquare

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

/-- The unit and its image have a live sum. Intersect the two
    positive tests and read that intersection along its own direction.
    A normalizing contact there rules out a blank result. -/
theorem silence_live (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q)
    (zero : Origin Q o)
    (ee : Q e e)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (df : Q d f)
    (unit : ∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b)
    (pair : sc_pair Q H H) (fu : Contact.A Q f u) (fv : Contact.A Q f v)
    (uv : H u v) (hit : Q u v) (ea : H e a) :
    ∃ c t, CrossReading Q e f d e a c ∧ Q c t := by
  have off := echo_off sym norm ee fe (.inl am_refl) fv ee (sym _ _ hit)
  obtain ⟨k,ek,vk⟩ := join e v off
  have ke := sym _ _ ek
  have kv := sym _ _ vk
  obtain ⟨t,kt,dir,_⟩ := normalize_target sym norm ke
  have along := (dir k).mp (.inl am_refl)
  obtain ⟨c,ec,kc⟩ := echo_project sym norm zero ke
    (x:=k) (.inl ⟨t,along,kt⟩)
  obtain ⟨w,vw⟩ := pair.1.1 v
  have uw := silence_square sym norm pair uv hit uv vw
  have wa := (diag_pair sym pair vw ea).mpr ((frame_directional sym).mpr (rb_shift_meet sym vk ek))
  have ku := echo_read sym norm (sym _ _ df) fv kv hit
  refine ⟨c,t,unit k a c ke ?_,(kc t along).mp kt⟩
  exact ⟨.inl am_refl,frame_direction.mpr (pair.1.aligned ea),ec,u,k,fu,
    fun i ki => (uw i).trans (wa i ki),(frame_directional sym).mpr (rb_shift_meet sym ke ee),ku,kc⟩

/-- On a pair of contacting representatives the only possible
    involution is the identity. Its action exchanges the summands
    of a live sum and therefore fixes a positive cell. -/
theorem silence_fixed (r : ∀ k x, Q k x ↔ EchoContact Q k x)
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
    (fill : ∀ a b, Contact.A Q e a → Contact.A Q e b → ∃ c, CrossReading Q e f d a b c)
    (comm : hs_pair_order Q)
    (opposite : CrossReading Q e f d e n o)
    (pair : sc_pair Q H H) (fu : Contact.A Q f u) (fv : Contact.A Q f v)
    (uv : H u v) (hit : Q u v) : Q u u := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  obtain ⟨a,ea⟩ := pair.1.1 e
  obtain ⟨b,ab⟩ := pair.1.1 a
  have eb := silence_square sym norm pair uv hit ea ab
  obtain ⟨c,t,h,ct⟩ := silence_live sym norm zero ee ((perp e).1.mp (.inl am_refl))
    join df unit pair fu fv uv hit ea
  obtain ⟨i,ci⟩ := pair.1.1 c
  have swapped := corner_name (corner_pair sym pair ea ab ci h) am_refl (am_rev eb) am_refl
  have row := silence_exchange r zero ee perp probe both de df assoc fill comm opposite h swapped
  have eq := echo_pin sym norm (repeat_paired.mpr pair) ci uv ct ((row t).mp ct)
  exact (eq u).mpr (sym _ _ hit)

/-- A second unit is recovered from the comparisons on its
    direction. No self-contact of the initial representative is used. -/
theorem silence_second (r : ∀ k x, Q k x ↔ EchoContact Q k x)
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
    (comm : hs_pair_order Q) :
    ∃ u, Contact.A Q f u ∧ Q u u := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have fe := (perp e).1.mp (.inl am_refl)
  have fill := silence_total sym norm zero ee fe probe join de df
  rcases silence_opposite r zero ee fe probe join both de df assoc fill with ff|⟨_,opp⟩
  · exact ⟨f,.inl am_refl,ff⟩
  obtain ⟨_,u,_,pair,fu,fv,uv,hit⟩ := silence_pair sym norm comm (sym _ _ df)
  exact ⟨u,fu,silence_fixed r zero ee perp probe join both de df unit assoc fill comm opp
    pair fu fv uv hit⟩

#print axioms silence_live
#print axioms silence_fixed
#print axioms silence_second
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
