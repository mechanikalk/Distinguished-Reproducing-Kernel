import RHExactClosure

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


/-- Within a single direction, equality of rows is stable under
    double negation. The live case has an actual positive witness. -/
theorem probe_stable (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (tb : Q t b) (tu : Contact.A Q t u) (tv : Contact.A Q t v)
    (nn : ¬ ¬ Contact.Row Q u v) : Contact.Row Q u v := by
  rcases echo_cases sym p tb u with blank|⟨s,us⟩
  · exact fun a => ⟨fun ua => (blank a ua).elim,
      fun va => (nn (fun row => blank a ((row a).mpr va))).elim⟩
  rcases (echo_line sym p tb tu us v).mp tv with row|no
  · exact am_rev row
  exact (nn (fun row => no ⟨s,us,(row s).mp us⟩)).elim

/-- Agreement on references meeting k suffices on its silent rows.
    For a silent test t, compare both returns along t at a joint
    reference. Only double negation of a joint reference is used. -/
theorem probe_row (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (ks : Q k s) (cells : ∀ k t x, Q k t → ∃ v, ReturnedCell Q k x v)
    (test : ∀ f i j r, (∀ b, Contact.A Q k b → ¬ Q f b) →
        (∀ b, Contact.A Q k b → ¬ Q i b) → ReturnedCell Q f i j →
        Q r k → Contact.Agree Q r i j)
    (qi : ∀ b, Contact.A Q k b → ¬ Q i b) (qj : ∀ b, Contact.A Q k b → ¬ Q j b)
    (first : ∀ r, Q r k → Contact.Agree Q r i j) : Contact.Row Q i j := by
  intro t
  obtain ⟨a,ha⟩ := cells k s t ks
  rcases echo_cases sym p ks a with empty|⟨b,ab⟩
  · have quiet (l : X) (kl : Contact.A Q k l) (tl : Q t l) := empty l ((ha.1 l kl).mp tl)
    rcases echo_cases sym p ks t with blank|⟨b,tb⟩
    · exact ⟨fun it => (blank i (sym _ _ it)).elim,fun jt => (blank j (sym _ _ jt)).elim⟩
    obtain ⟨u,hi⟩ := cells t b i tb
    obtain ⟨v,hj⟩ := cells t b j tb
    have tu := exact_axis sym tb hi
    have tv := exact_axis sym tb hj
    have off := echo_off sym p tb quiet (.inl am_refl) (.inl am_refl) tb ks
    have row : Contact.Row Q u v := by
      apply probe_stable sym p tb tu tv
      intro no
      apply off
      right
      rintro ⟨l,tl,kl⟩
      have kl := sym _ _ kl
      apply no
      apply echo_separate sym p tl tu tv
      intro w lw
      exact (test t i u l quiet qi hi kl w lw).symm.trans
        ((first l kl w lw).trans (test t j v l quiet qj hj kl w lw))
    exact (hi.1 t (.inl am_refl)).trans ((row t).trans (hj.1 t (.inl am_refl)).symm)
  obtain ⟨l,al,dir,_⟩ := normalize_target sym p ab
  have kl := (dir k).mp (exact_axis sym ks ha)
  have tl := (ha.1 l kl).mpr al
  obtain ⟨_,_,pair,move⟩ := echo_move sym p ks kl (sym _ _ tl)
  obtain ⟨r,rt⟩ := pair.2.1.2.1 t
  have rk := ((sc_swap sym pair).2.2 rt move).mpr tl
  exact first r rk t (frame_direction.mpr ((pair.2.1.2.2 rt r).mp am_unit))

#print axioms probe_stable
#print axioms probe_row
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
