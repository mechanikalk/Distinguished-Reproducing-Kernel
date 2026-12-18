import RHReadingPair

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


/-- A diagonal reading can be blank precisely at a blank input. -/
theorem raw_diagonal (h : DirectionTests Q e) (d : RawRead Q e x x a) :
    Origin Q a ↔ Origin Q x := by
  obtain ⟨_,_,_,_,_,w⟩ := contact_chart h
  have val := (raw_pair h.2.1 h.2.2.1 w x x a).mp d
  exact (am_is_zero w).trans ((ah_anisotropic w val).trans (am_is_zero w).symm)

/-- For a proposed whole-table rule the remaining geometric tests
    are visible in the theorem statement. No new definition of the
    primitive datum is needed. -/
theorem raw_criterion :
    DirectionTests Q e ↔ (∀ x y, Q x y → Q y x) ∧ Q e e ∧ WholeReading Q e ∧
    ∃ R S f j, ContactTransport Q R S ∧ R f e ∧ R e j ∧ Q j j ∧
      (∀ x u, R x u → ∀ y, Contact.A Q y x → ¬ Q y u) ∧
      (∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y) ∧
      (∃ M y, ContactForward Q f M ∧ M f y ∧ Q y e) ∧
      ∀ x, Q x e → ∃ U V a i, ContactTransport Q U V ∧
        U x a ∧ U e i ∧ Q a i ∧ ∀ t, Contact.A Q f t → ¬ Q a t := by
  refine ⟨fun h => ⟨h.1,h.2.1,raw_complete h,h.2.2.2.2⟩,?_⟩
  rintro ⟨sym,loop,all,rest⟩
  exact ⟨sym,loop,((raw_whole sym loop).mp all).1,raw_projection sym loop all,rest⟩

#print axioms raw_diagonal
#print axioms raw_criterion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
