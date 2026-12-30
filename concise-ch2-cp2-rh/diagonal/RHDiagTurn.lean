import RHDiagNormalized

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

/-- Transfers off both marks now use commutation proved separately.
    The case split is on the second reading. At a blank the
    comparison holds directly. -/
theorem diag_turn (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (slide : Slide Q f (LocalStep Q e f))
    (comm : hs_pair_order Q)
    (de : Q d e) (df : Q d f)
    (ce : Q c e) (dc : ∀ t, Contact.A Q d t → ¬ Q c t)
    (x : X) : ∃ v, PathTurn Q f e x v := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have single : ∀ {a x u v}, AxisSum Q f o a x u → AxisSum Q f o a x v → SameRow Q u v :=
    fun {_ _ _ _} => diag_single r zero ee fe eq
  obtain ⟨j,fj,jj,_,ej⟩ := diag_first r zero ee ff fe probe eq slide single comm de df ce dc
  rcases probe f x with ⟨t,ft,xt⟩|miss
  · obtain ⟨_,_,g,h⟩ := echo_move sym norm ff ft (sym _ _ xt)
    obtain ⟨p,px⟩ := g.2.1.2.1 x
    have pf := ((sc_swap sym g).2.2 px h).mpr xt
    obtain ⟨q,qe,pq⟩ := diag_pencil r zero ee ff fe probe join eq slide pf
    have turn := diag_normalized r zero ee ff fe probe eq slide comm de df fj jj ej pf qe pq
    obtain ⟨v,vq⟩ := g.1.2.1 q
    exact ⟨v,diag_extend r ee comm (sc_swap sym g) px vq turn⟩
  have ex := (spin_axis sym ee (echo_run sym norm ee fe) eq
    ((spin_quiet sym).mpr fe)).mp ((spin_quiet sym).mpr miss)
  rcases diag_reach sym norm ee x ex with blank|⟨_,_,g,h⟩
  · exact ⟨x,(incidence_turn sym ee (normalize_axis sym norm ee)).mp (blank_self sym blank)⟩
  obtain ⟨v,vj⟩ := g.2.1.2.1 j
  exact ⟨v,diag_extend r ee comm g h vj ej⟩

/-- A single direction suffices for the old turn tests. -/
theorem diag_line (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (test : ∀ k x a u v, Q k e → (k = d ∨ Contact.A Q f x) → Contact.A Q e a →
      Contact.Agree Q k x a → LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v)
    (turn : ∀ x, Contact.A Q d x → ∃ v, PathTurn Q f e x v) :
    hs_pair_order Q ∧ ∀ x, ∃ v, PathTurn Q f e x v := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  obtain ⟨c,dc⟩ := turn d (.inl (fun _ => Iff.rfl))
  have ce := ((incidence_match sym ee (normalize_axis sym norm ee)).mpr
    (dc.2 f e ff ee fe) Eq Eq (repeat_paired.mpr (sc_refl Q)) c f rfl rfl).mpr (sym _ _ df)
  have eq := diag_reflect r zero ee ff fe probe join both de df test ce dc.1
  obtain ⟨n,en,no⟩ := diag_predecessor r zero ee ff fe probe de df ce dc.1
  have slide := diag_slide r zero ee fe eq en no
  have comm : hs_pair_order Q := diag_order r zero ee ff fe probe join eq de df
    (fun _ => diag_pencil r zero ee ff fe probe join eq slide) turn
  exact ⟨comm,diag_turn r zero ee ff fe probe join eq slide comm de df ce dc.1⟩

#print axioms diag_turn
#print axioms diag_line
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
