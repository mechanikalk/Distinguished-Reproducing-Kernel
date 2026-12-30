import RHCornerSolve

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

/-- At a blank first argument the unit in the second slot is unchanged. -/
theorem corner_zero (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (de : Q d e) (df : Q d f) :
    CrossReading Q e f d o e e := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have ff : Contact.A Q f f := .inl (fun _ => Iff.rfl)
  have u : Contact.A Q e e := .inl (fun _ => Iff.rfl)
  have same := (frame_directional sym).mpr (rb_shift_meet sym (sym _ _ df) (sym _ _ de))
  refine ⟨.inr (fun ⟨t,_,ot⟩ => zero t ot),u,u,f,f,ff,same,?_,fun _ _ => Iff.rfl,same⟩
  exact fun t et => ⟨fun h => (echo_quiet sym norm ee fe et ff (sym _ _ h)).elim,
    fun h => (zero t h).elim⟩

theorem corner_one (zero : Origin Q o)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b) :
    CrossReading Q e f d e o e := by
  have u : Contact.A Q e e := .inl (fun _ => Iff.rfl)
  have silent (k : X) : Contact.A Q k o := .inr (fun ⟨t,_,ot⟩ => zero t ot)
  exact ⟨u,silent e,u,o,e,silent f,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,
    fun t ft => ⟨fun h => (fe t ft h).elim,fun h => (zero t h).elim⟩,fun _ _ => Iff.rfl⟩

/-- The joint contact is self-contacting exactly when the diagonal
    reading is idempotent at the first unit. -/
theorem corner_cell (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (ee : Q e e)
    (ff : Q f f)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f) :
    Q d d ↔ CrossReading Q e f d e e e := by
  obtain ⟨sym,_⟩ := echo_contact.mpr r
  have u : Contact.A Q e e := .inl (fun _ => Iff.rfl)
  have v : Contact.A Q f f := .inl (fun _ => Iff.rfl)
  have fe := (frame_directional sym).mpr (rb_shift_meet sym (sym _ _ df) (sym _ _ de))
  have first := (frame_directional sym).mpr (rb_shift_meet sym de ee)
  have second := (frame_directional sym).mpr (rb_shift_meet sym df ff)
  exact ⟨fun h => ⟨u,u,u,f,d,v,fe,first,second,
    (frame_directional sym).mpr (rb_shift_meet sym h (sym _ _ de))⟩,
    fun h => (diag_value r both df h first second v fe d (.inl (fun _ => Iff.rfl))).mpr
      (sym _ _ de)⟩

/-- A live value z absorbed on the right by e forces z ⊕ z = z.
    Transporting that equality to the unit forces diagonal self-contact. -/
theorem corner_absorb (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (assoc : ∀ a b c u v, CrossReading Q e f d a b c → CrossReading Q e f d e a u →
      CrossReading Q e f d e c v → CrossReading Q e f d u b v)
    (zl : Q z l) (absorb : CrossReading Q e f d e z e) : Q d d := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have ez := absorb.2.1
  obtain ⟨x,xe⟩ := corner_left r zero ee ff fe probe join de df ez zl
  have zz : CrossReading Q e f d z z z := by
    rcases echo_cases sym norm ee x with empty|⟨s,xs⟩
    · have ze := diag_unique r both de df xe (corner_zero r empty ee fe de df)
      exact corner_name absorb (am_rev ze) am_refl (am_rev ze)
    exact corner_assoc r ee assoc xs absorb xe xe
  obtain ⟨_,_,pair,move⟩ := echo_move sym norm ee ez zl
  exact (corner_cell r ee ff both de df).mpr
    (corner_pair sym (rb_shift_back pair) move move move zz)

#print axioms corner_zero
#print axioms corner_one
#print axioms corner_cell
#print axioms corner_absorb
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
