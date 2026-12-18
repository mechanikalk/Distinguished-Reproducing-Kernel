import RHSilenceSolve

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

/-- If the unit law is idempotent then every live row contacts
    itself, including the original unnormalized mark f. -/
theorem silence_loops (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (assoc : ∀ a b c u v, CrossReading Q e f d a b c → CrossReading Q e f d e a u →
      CrossReading Q e f d e c v → CrossReading Q e f d u b v)
    (back : ∀ a s, Contact.A Q e a → Q a s → ∃ b, CrossReading Q e f d a b e)
    (id : CrossReading Q e f d e e e) :
    ∀ x y, Q x y → Q x x := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have thin (i j : X) (ei : Contact.A Q e i) (ij : Q i j) : Contact.Row Q i e := by
    obtain ⟨x,h⟩ := silence_left sym norm zero ee fe probe join de df ei ij
    rcases echo_cases sym norm ee x with empty|⟨s,xs⟩
    · exact diag_unique r both de df h (corner_zero r empty ee fe de df)
    obtain ⟨_,_,pair,ex⟩ := echo_move sym norm ee h.1 xs
    obtain ⟨_,g⟩ := back x s h.1 xs
    have xx := corner_pair sym pair ex ex ex id
    exact diag_unique r both de df (corner_assoc r ee assoc xs g xx h) g
  exact fun _ _ => corner_loops sym norm ee thin

/-- Absorption of a live summand forces idempotence, even before
    a unit on the second direction has been constructed. -/
theorem silence_absorb (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (assoc : ∀ a b c u v, CrossReading Q e f d a b c → CrossReading Q e f d e a u →
      CrossReading Q e f d e c v → CrossReading Q e f d u b v)
    (zl : Q z l) (h : CrossReading Q e f d e z e) : CrossReading Q e f d e e e := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  obtain ⟨x,xe⟩ := silence_left sym norm zero ee fe probe join de df h.2.1 zl
  have zz : CrossReading Q e f d z z z := by
    rcases echo_cases sym norm ee x with empty|⟨s,xs⟩
    · have ze := diag_unique r both de df xe (corner_zero r empty ee fe de df)
      exact corner_name h (am_rev ze) am_refl (am_rev ze)
    exact corner_assoc r ee assoc xs h xe xe
  obtain ⟨_,_,pair,move⟩ := echo_move sym norm ee h.2.1 zl
  exact corner_pair sym (rb_shift_back pair) move move move zz

/-- Either f itself is a unit or the first unit has an additive
    opposite. This split does not test f for self-contact. -/
theorem silence_opposite (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (assoc : ∀ a b c u v, CrossReading Q e f d a b c → CrossReading Q e f d e a u →
      CrossReading Q e f d e c v → CrossReading Q e f d u b v)
    (fill : ∀ a b, Contact.A Q e a → Contact.A Q e b → ∃ c, CrossReading Q e f d a b c) :
    Q f f ∨ ∃ n, CrossReading Q e f d e n o := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have back := silence_right sym norm zero ee fe probe join de df
  have u : Contact.A Q e e := .inl am_refl
  obtain ⟨a,dbl⟩ := fill e e u u
  have done {i j} (h : CrossReading Q e f d e i j) (zj : Origin Q j) :
      ∃ n, CrossReading Q e f d e n o :=
    ⟨i,corner_name h am_refl am_refl (fun t => ⟨fun g => (zj _ g).elim,fun g => (zero _ g).elim⟩)⟩
  rcases echo_cases sym norm ee a with empty|⟨s,as'⟩
  · exact .inr (done dbl empty)
  obtain ⟨b,ab⟩ := back a s dbl.2.2.1 as'
  obtain ⟨z,eb⟩ := fill e b u ab.2.1
  rcases echo_cases sym norm ee z with blank|⟨l,zl⟩
  · exact .inr (done eb blank)
  obtain ⟨v,ez⟩ := fill e z u eb.2.2.1
  have ve := diag_unique r both de df (assoc e b z a v eb dbl ez) ab
  have id := silence_absorb r zero ee fe probe join both de df assoc zl
    (corner_name ez am_refl am_refl ve)
  exact .inl (silence_loops r zero ee fe probe join both de df assoc back id f d (sym _ _ df))

#print axioms silence_loops
#print axioms silence_absorb
#print axioms silence_opposite
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
