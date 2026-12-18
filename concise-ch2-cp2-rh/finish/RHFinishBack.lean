import RHFinishCompare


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



/-- Recover the cell comparison directly from the old set equality.
    No witnesses for the missing sides are assumed here. -/
theorem finish_back (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o)
    (target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v)
    (zero : Origin Q o) (ee : Q e e) (whole : WholeReading Q e)
    (tag : ∀ k x a, Q k e → (RawRead Q e k x a ↔
      Contact.A Q e a ∧ Contact.Agree Q k x a))
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v)) :
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k x y p q t s, Q k e → Q p e → Q q e → Contact.A Q f t → Contact.A Q f s →
      Contact.Agree Q f x y → Contact.Agree Q f p t → Contact.Agree Q f q s →
      Contact.Match Q d t e x → Contact.Match Q d p e y → Contact.Match Q d s k x →
      Contact.Match Q k y d q := by
  intro f d quiet de df k x y p q t s ke pe qe ft fs xy pt qs dt dp ds
  obtain ⟨run,total⟩ := (raw_whole sym ee).mp whole
  obtain ⟨a,xa⟩ := total e x
  obtain ⟨l,fl,xl⟩ := reach_self sym flat reg resolve target (sym _ _ df) x
  obtain ⟨b,rb⟩ := total k l
  obtain ⟨z,xz⟩ := total k x
  obtain ⟨u,yu⟩ := total e y
  obtain ⟨v,yv⟩ := total k y
  obtain ⟨w,qw⟩ := total d q
  have r := law f d quiet de df
  have fe (i : X) (fi : Contact.A Q f i) (ei : Q e i) :=
    reach_quiet sym flat reg (sym _ _ df) quiet fi (.inl am_refl) (sym _ _ ei)
  have az : CrossReading Q e f k a b z :=
    ⟨xa.1,rb.1,xz.1,l,x,fl,((tag k l b ke).mp rb).2,((tag e x a ee).mp xa).2,xl,
      ((tag k x z ke).mp xz).2⟩
  have au : CrossReading Q e f d e a u :=
    ⟨.inl am_refl,xa.1,yu.1,t,p,ft,
      ((tag d t a de).mp (raw_of_match sym ee run xa.1 (raw_chain dt xa.2.1))).2,
      reach_read sym flat ee (.inl am_refl) pe ee,pt,
      ((tag d p u de).mp (raw_of_match sym ee run yu.1 (raw_chain dp yu.2.1))).2⟩
  have uv : CrossReading Q e f k u b v :=
    ⟨yu.1,rb.1,yv.1,l,y,fl,((tag k l b ke).mp rb).2,((tag e y u ee).mp yu).2,
      fun i fi => (xy i fi).symm.trans (xl i fi),((tag k y v ke).mp yv).2⟩
  have zw : CrossReading Q e f d e z w :=
    ⟨.inl am_refl,xz.1,qw.1,s,q,fs,
      ((tag d s z de).mp (raw_of_match sym ee run xz.1 (raw_chain ds xz.2.1))).2,
      reach_read sym flat ee (.inl am_refl) qe ee,qs,((tag d q w de).mp qw).2⟩
  have vw := reach_unique sym flat reg target zero ee fe r z v w ((r k a b z u v ke az au).mp uv) zw
  exact raw_chain (reread_rename sym ee run yv vw).2.1 (raw_flip qw.2.1)

#print axioms finish_back
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
