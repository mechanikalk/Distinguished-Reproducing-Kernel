import RHAnchorClosure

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

/-- The partition at an admissible unit coincides with the
    partition of the entire actions, including all input points. -/
theorem anchor_actions (s : rax_solution Q e K L) (x y u v : X) :
    let C := CellAction Q (CalFirst (Contact.Agree Q))
    let B := CellAction Q (CalSecond (Contact.Agree Q))
    ((∃ z, K x y z ∧ K u v z) ↔ ∀ p z, C x y p z ↔ C u v p z) ∧
    ((∃ z, L x y z ∧ L u v z) ↔ ∀ p z, B x y p z ↔ B u v p z) := by
  intro C B
  obtain ⟨o,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  have c := act_cell s (ra_origin w)
  obtain ⟨⟨a,ka,_⟩,b,lb,_⟩ := ac_total w x y
  have one := (compact_entries w k).2.1
  have two := (partner_entries w l).2.1
  constructor
  · constructor
    · rintro ⟨t,h,g⟩ p z
      exact ((c x y p z).1.trans (act_apply w one h)).trans
        ((c u v p z).1.trans (act_apply w one g)).symm
    intro eq
    have h := (k _ _ _).mpr ka
    exact ⟨a,h,(act_read s u v a).1.mp ((eq e a).mp ((act_read s x y a).1.mpr h))⟩
  constructor
  · rintro ⟨t,h,g⟩ p z
    exact ((c x y p z).2.trans (act_apply w two h)).trans
      ((c u v p z).2.trans (act_apply w two g)).symm
  intro eq
  have h := (l _ _ _).mpr lb
  exact ⟨b,h,(act_read s u v b).2.mp ((eq e b).mp ((act_read s x y b).2.mpr h))⟩

/-- The criterion does not start with an accepted table. For an
    arbitrary comparison E on pairs of positions, detect contacts,
    compute the corresponding action, and compare it with itself
    across positions. Exact return and the datum on the reconstructed
    relation characterize precisely the patterns that occur. -/
theorem anchor_return {E : X → X → X → X → Prop} :
    let T := PatternContact E
    let hit := ∃ j, T j j
    let C := CellAction T (CalFirst (Contact.Agree T))
    let B := CellAction T (CalSecond (Contact.Agree T))
    let A (x y p z : X) := (¬ hit ∧ C x y p z) ∨ (hit ∧ B x y p z)
    (∃ (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop), Concise.ContactInput.datum Q ∧
      ContactLevel Q e e ∧ Concise.ContactInput.observe Q e K L ∧
      ((∀ x y u v, E x y u v ↔ ∃ z, K x y z ∧ K u v z) ∨
       (∀ x y u v, E x y u v ↔ ∃ z, L x y z ∧ L u v z))) ↔
    Concise.ContactInput.datum T ∧ ∀ x y u v, E x y u v ↔ ∀ p z, A x y p z ↔ A u v p z := by
  intro T hit C B A
  have direct (no : ¬ hit) (x y p z : X) : A x y p z ↔ C x y p z :=
    ⟨fun a => (a.resolve_right (fun t => no t.1)).2,fun c => .inl ⟨no,c⟩⟩
  have other (yes : hit) (x y p z : X) : A x y p z ↔ B x y p z :=
    ⟨fun a => (a.resolve_left (fun t => t.1 yes)).2,fun b => .inr ⟨yes,b⟩⟩
  have transfer (F : X → X → X → X → Prop) (eq : ∀ x y p z, A x y p z ↔ F x y p z)
      (x y u v : X) :
      (∀ p z, A x y p z ↔ A u v p z) ↔ ∀ p z, F x y p z ↔ F u v p z :=
    ⟨fun h p z => (eq x y p z).symm.trans ((h p z).trans (eq u v p z)),
     fun h p z => (eq x y p z).trans ((h p z).trans (eq u v p z).symm)⟩
  constructor
  · rintro ⟨Q,e,K,L,h,loop,obs,pattern⟩
    have s := ((anchor_admit h).2 e K L).mpr ⟨loop,obs⟩
    have source := (hs_member_read ((anchor_selection h).2 e K L ⟨loop,obs⟩ E pattern)).1
    refine ⟨source,?_⟩
    rcases pattern with k|l
    · have link := anchor_detect (hs_face_of s).1 k
      have t := (hs_input_faces s).mpr (.inl link)
      obtain ⟨_,_,_,_,_,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp t)
      have no : ¬ hit := by
        rintro ⟨j,jj⟩
        exact (hs_face_order s).1 ((link e e).mp ((ap_contact ((un_level w).mpr (.inl jj))).mp jj))
      exact fun x y u v => (k x y u v).trans
        ((anchor_actions t x y u v).1.trans (transfer C (direct no) x y u v).symm)
    have link := anchor_detect (hs_face_of s).2 l
    have t := (hs_input_faces s).mpr (.inr link)
    have yes : hit := ⟨e,(link e e).mpr (hs_face_order s).2⟩
    exact fun x y u v => (l x y u v).trans
      ((anchor_actions t x y u v).2.trans (transfer B (other yes) x y u v).symm)
  rintro ⟨source,same⟩
  obtain ⟨e,K,L,s,_⟩ := hs_exact_criterion.mp source
  obtain ⟨loop,obs⟩ := ((anchor_admit source).2 e K L).mp s
  refine ⟨T,e,K,L,source,loop,obs,?_⟩
  obtain ⟨_,_,_,_,_,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  rcases rt_decide w with yes|off
  · right
    exact fun x y u v => (same x y u v).trans
      ((transfer B (other ⟨e,yes⟩) x y u v).trans (anchor_actions s x y u v).2.symm)
  have no : ¬ hit := by
    rintro ⟨j,jj⟩
    exact off ((ap_contact ((un_level w).mpr (.inl jj))).mp jj)
  exact .inl (fun x y u v => (same x y u v).trans
    ((transfer C (direct no) x y u v).trans (anchor_actions s x y u v).1.symm))

#print axioms anchor_actions
#print axioms anchor_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
