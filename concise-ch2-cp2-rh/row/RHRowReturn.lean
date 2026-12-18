import RHRowSelection

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B R S N T : X → X → Prop}
variable {U V : X → X → X → Prop}

/-- For an arbitrary ternary proposal, compute contacts by completion.
    The return test itself compares only entries in a single row.
    Cross-row coherence is a consequence for every accepted proposal. -/
theorem row_return {W : X → X → X → Prop} :
    let E := RowCompletion W
    let T := PatternContact E
    let hit := ∃ j, T j j
    let C := CellAction T (CalFirst (Contact.Agree T))
    let B := CellAction T (CalSecond (Contact.Agree T))
    let A (x y p z : X) := (¬ hit ∧ C x y p z) ∨ (hit ∧ B x y p z)
    (∃ (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop), Concise.ContactInput.datum Q ∧
      ContactLevel Q e e ∧ Concise.ContactInput.observe Q e K L ∧
      ((∀ x y v, W x y v ↔ ∃ z, K x y z ∧ K x v z) ∨
       (∀ x y v, W x y v ↔ ∃ z, L x y z ∧ L x v z))) ↔
    Concise.ContactInput.datum T ∧ ∀ x y v, W x y v ↔ ∀ p z, A x y p z ↔ A x v p z := by
  intro E T hit C B A
  constructor
  · rintro ⟨Q,e,K,L,h,loop,obs,pattern⟩
    obtain ⟨fk,fl⟩ := hs_face_of (((anchor_admit h).2 e K L).mpr ⟨loop,obs⟩)
    have full := pattern.imp (row_complete fk) (row_complete fl)
    obtain ⟨source,same⟩ := (anchor_return (E:=E)).mp ⟨Q,e,K,L,h,loop,obs,full⟩
    refine ⟨source,fun x y v => Iff.trans ?_ (same x y x v)⟩
    rcases pattern with left|right
    · exact (left x y v).trans (row_complete fk left x y x v).symm
    exact (right x y v).trans (row_complete fl right x y x v).symm
  rintro ⟨source,same⟩
  obtain ⟨e,K,L,s,_⟩ := hs_exact_criterion.mp source
  obtain ⟨loop,obs⟩ := ((anchor_admit source).2 e K L).mp s
  refine ⟨T,e,K,L,source,loop,obs,?_⟩
  have transfer (F : X → X → X → X → Prop) (eq : ∀ x y p z, A x y p z ↔ F x y p z)
      (x y v : X) : W x y v ↔ ∀ p z, F x y p z ↔ F x v p z := by
    apply (same x y v).trans
    exact ⟨fun g p z => (eq x y p z).symm.trans ((g p z).trans (eq x v p z)),
      fun g p z => (eq x y p z).trans ((g p z).trans (eq x v p z).symm)⟩
  obtain ⟨_,_,_,_,_,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  rcases rt_decide w with yes|off
  · have pos : hit := ⟨e,yes⟩
    have other (x y p z : X) : A x y p z ↔ B x y p z :=
      ⟨fun a => (a.resolve_left (fun t => t.1 pos)).2,fun b => .inr ⟨pos,b⟩⟩
    exact .inr (fun x y v => (transfer B other x y v).trans (anchor_actions s x y x v).2.symm)
  have no : ¬ hit := by
    rintro ⟨j,jj⟩
    exact off ((ap_contact ((un_level w).mpr (.inl jj))).mp jj)
  have first (x y p z : X) : A x y p z ↔ C x y p z :=
    ⟨fun a => (a.resolve_right (fun t => no t.1)).2,fun c => .inl ⟨no,c⟩⟩
  exact .inl (fun x y v => (transfer C first x y v).trans (anchor_actions s x y x v).1.symm)

#print axioms row_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
