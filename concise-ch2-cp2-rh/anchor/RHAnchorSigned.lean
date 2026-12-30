import RHAnchorCell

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

/-- A contact at a reported entry is precisely the blank case.
    This holds for either face under any equivalent presentation. -/
theorem anchor_blank (face : hs_face K) (link : Equivalent Q (Links K)) (out : K x y z) :
    Q x y ↔ Origin Q z := by
  obtain ⟨e,s|s⟩ := hs_face_runs.mp face
  · have t := (hs_input_faces s).mpr (.inl link)
    obtain ⟨o,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp t)
    apply (link x y).trans
    apply ((hs_links_cells w k l).1 x y).trans
    exact ⟨fun zero => (am_is_zero w).mpr ((compact_entries w k).2.1 x y z o out zero),
      fun zero => (k _ _ _).mpr ((ac_move w am_refl am_refl ((am_is_zero w).mp zero)).1
        ((k _ _ _).mp out))⟩
  have t := (hs_input_faces s).mpr (.inr link)
  obtain ⟨o,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp t)
  apply (link x y).trans
  apply ((hs_links_cells w k l).2 x y).trans
  exact ⟨fun zero => (am_is_zero w).mpr ((partner_entries w l).2.1 x y z o out zero),
    fun zero => (l _ _ _).mpr ((ac_move w am_refl am_refl ((am_is_zero w).mp zero)).2
      ((l _ _ _).mp out))⟩

/-- Read a table and its mate without specifying their order. The
    existence of a diagonal contact determines that order, and one
    observation tests any proposed unit at any cell. -/
theorem anchor_signed (face : hs_face K) (link : Equivalent Q (Links K)) :
    let C := CellAction Q (CalFirst (Contact.Agree Q))
    let B := CellAction Q (CalSecond (Contact.Agree Q))
    let hit := ∃ t, Q t t
    let A (x y p z : X) := (¬ hit ∧ C x y p z) ∨ (hit ∧ B x y p z)
    let D (x y p z : X) := (¬ hit ∧ B x y p z) ∨ (hit ∧ C x y p z)
    (∀ x y z, K x y z → ∀ p, A x y p z ↔ Q x y ∨ hs_unit K p) ∧
    ∀ p, hs_unit K p → ∀ x y z, (A x y p z ↔ K x y z) ∧ (D x y p z ↔ hs_mate K x y z) := by
  intro C B hit A D
  obtain ⟨e,s|s⟩ := hs_face_runs.mp face
  · have t := (hs_input_faces s).mpr (.inl link)
    obtain ⟨_,_,_,_,_,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp t)
    have off : ¬ hit := by
      rintro ⟨i,ii⟩
      exact (hs_face_order s).1 ((link e e).mp ((ap_contact ((un_level w).mpr (.inl ii))).mp ii))
    have take {P S : Prop} : (¬ hit ∧ P ∨ hit ∧ S) ↔ P :=
      ⟨fun h => (h.resolve_right (fun g => off g.1)).2,fun h => .inl ⟨off,h⟩⟩
    constructor
    · intro x y z out p
      exact take.trans (((anchor_read t x y z p).1 out).trans
        (or_congr (anchor_blank face link out).symm (hs_common_unit t).1.symm))
    intro p hp x y z
    have r := act_read (hs_rebase_solution t ((hs_common_unit t).1.mp hp)) x y z
    exact ⟨take.trans r.1,take.trans r.2⟩
  have t := (hs_input_faces s).mpr (.inr link)
  have onD : hit := ⟨e,(link e e).mpr (hs_face_order s).2⟩
  have take {P S : Prop} : (¬ hit ∧ P ∨ hit ∧ S) ↔ S :=
    ⟨fun h => (h.resolve_left (fun g => g.1 onD)).2,fun h => .inr ⟨onD,h⟩⟩
  constructor
  · intro x y z out p
    exact take.trans (((anchor_read t x y z p).2 out).trans
      (or_congr (anchor_blank face link out).symm (hs_common_unit t).2.symm))
  intro p hp x y z
  have r := act_read (hs_rebase_solution t ((hs_common_unit t).2.mp hp)) x y z
  exact ⟨take.trans r.2,take.trans r.1⟩

/-- A single non-contact observation fixes both tables for every
    input. The returned formulas use only the contact pattern and
    this one observation. They require no designated origin or unit. -/
theorem anchor_once (face : hs_face K) (link : Equivalent Q (Links K))
    (out : K x y z) (live : ¬ Q x y) :
    let C := CellAction Q (CalFirst (Contact.Agree Q))
    let B := CellAction Q (CalSecond (Contact.Agree Q))
    let hit := ∃ t, Q t t
    let A (u v p a : X) := (¬ hit ∧ C u v p a) ∨ (hit ∧ B u v p a)
    let D (u v p a : X) := (¬ hit ∧ B u v p a) ∨ (hit ∧ C u v p a)
    (∃ p, A x y p z) ∧ (∀ p, A x y p z ↔ hs_unit K p) ∧
    (∀ u v a, K u v a ↔ ∃ p, A x y p z ∧ A u v p a) ∧
    (∀ u v a, hs_mate K u v a ↔ ∃ p, A x y p z ∧ D u v p a) := by
  intro C B hit A D
  obtain ⟨test,read⟩ := anchor_signed face link
  obtain ⟨e,unit⟩ := hs_face_unit face
  have sample (p : X) : A x y p z ↔ hs_unit K p :=
    (test x y z out p).trans ⟨fun q => q.resolve_left live,Or.inr⟩
  have start := (sample e).mpr unit
  refine ⟨⟨e,start⟩,sample,?_,?_⟩
  · intro u v a
    exact ⟨fun h => ⟨e,start,(read e unit u v a).1.mpr h⟩,
      fun ⟨p,t,h⟩ => (read p ((sample p).mp t) u v a).1.mp h⟩
  intro u v a
  exact ⟨fun h => ⟨e,start,(read e unit u v a).2.mpr h⟩,
    fun ⟨p,t,h⟩ => (read p ((sample p).mp t) u v a).2.mp h⟩

#print axioms anchor_blank
#print axioms anchor_signed
#print axioms anchor_once
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
