import ThermalOutputGrowth
import ThermalRemoveEmpty
import ThermalReachedRows

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- Evaluating the blank once gives exactly two rows. -/
theorem thermal_initial_sheet (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (a : X) :
    RetainedRows Q e o K L (SameRow Q o) a ↔ SameRow Q e a ∨ SameRow Q o a := by
  have empty : ∀ z, MatchedRows Q e o K L (SameRow Q o) z → SameRow Q o z := by
    intro z hit
    rcases thermal_empty_matched w kc lp (U':=fun _ => False)
        (W':=SameRow Q o) (fun _ oz => .inr oz) hit with bad|ok
    · obtain ⟨_,_,_,no,_⟩ := bad
      exact no.elim
    exact ok
  constructor
  · rintro (oa|⟨x,y,ox,_,ka⟩|⟨x,y,mx,_,la⟩)
    · exact .inr oa
    · exact .inl (thermal_empty_print w kc lp (.inl ox) (.inl ka))
    exact .inl (thermal_empty_print w kc lp (.inl (empty _ mx)) (.inr la))
  rintro (ea|oa)
  · exact .inr (.inl ⟨o,o,am_refl,am_refl,
      (kc _ _ _).mpr ((ac_move w am_refl am_refl ea).1 (ac_unit w (ap_zero w o)).1)⟩)
  exact .inl oa

/-- A full observation of the completed input agrees with cell
    replacement on the smaller collection. -/
theorem thermal_output_sheet (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {U' W' : X → Prop} (unit : ∀ z, SameRow Q e z → U' z)
    (keep : ∀ z, U' z → CellOutputs Q e o K L U' z)
    (cover : ∀ z, W' z ↔ U' z ∨ SameRow Q o z) :
    ∀ z, RetainedRows Q e o K L W' z ↔ CellOutputs Q e o K L U' z := by
  have sub : ∀ z, U' z → W' z := fun z uz => (cover z).mpr (.inl uz)
  have ue := unit e am_refl
  have bare := thermal_remove_empty w kc lp unit (fun z => (cover z).mp)
  intro z
  have read := thermal_output_contact w ee kc lp ue z
  constructor
  · rintro (wz|cells)
    · rcases (cover z).mp wz with uz|oz
      · exact keep z uz
      exact read.mpr (.inr oz)
    exact read.mpr (.inl (bare z cells))
  intro hit
  rcases (thermal_output_contact w ee kc lp (sub _ ue) z).mp
      (thermal_output_map Q e o K L sub z hit) with cells|oz
  · exact .inr cells
  exact .inl ((cover z).mpr (.inr oz))

/-- The two constructions agree one evaluation apart after
    completion by the unit's partner label. The next outputs need
    no such completion. -/
theorem thermal_output_history (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {U' : X → Prop} (run : OutputAfter Q e o K L n U') :
    ∃ j W', IntrinsicSum Q n e j ∧ RetentionAfter Q e o K L (SameRow Q o) j W' ∧
      (∀ z, W' z ↔ U' z ∨ SameRow Q o z) ∧
      ∀ z, RetainedRows Q e o K L W' z ↔ CellOutputs Q e o K L U' z := by
  let seen := fun i (V' : X → Prop) => ∃ j W', IntrinsicSum Q i e j ∧
    RetentionAfter Q e o K L (SameRow Q o) j W' ∧ ∀ z, W' z ↔ V' z ∨ SameRow Q o z
  have reach : OutputAfter Q e o K L n U' ∧ seen n U' := by
    refine run (fun i V' => OutputAfter Q e o K L i V' ∧ seen i V') ?_ ?_
    · intro i iz
      have first : IntrinsicSum Q i e e := an_swap w ((rc_add_zero w iz).mpr am_refl)
      have base : RetentionAfter Q e o K L (SameRow Q o) i (SameRow Q o) :=
        fun _ start _ => start i iz
      exact ⟨fun _ start _ => start i iz,e,_,first,thermal_retention_step base first,
        thermal_initial_sheet w kc lp⟩
    rintro i j V' ⟨earlier,b,W',ib,prev,cover⟩ ij
    obtain ⟨unit,keep⟩ := thermal_output_keep w ee kc lp earlier
    have same := thermal_output_sheet w ee kc lp unit keep cover
    obtain ⟨c,jc⟩ := (an_group w).reversible.toProbeSum.total j e
    have bc := (ag_rows w ((an_group w).single ib ij) am_refl am_refl).mpr jc
    refine ⟨fun F start next => next i j V' (earlier F start next) ij,
      c,_,jc,thermal_retention_step prev bc,?_⟩
    intro z
    refine (same z).trans ⟨fun hit => .inl hit,?_⟩
    rintro (hit|oz)
    · exact hit
    exact (thermal_output_contact w ee kc lp (unit e am_refl) z).mpr (.inr oz)
  obtain ⟨j,W',nj,prev,cover⟩ := reach.2
  obtain ⟨unit,keep⟩ := thermal_output_keep w ee kc lp run
  exact ⟨j,W',nj,prev,cover,thermal_output_sheet w ee kc lp unit keep cover⟩

#print axioms thermal_initial_sheet
#print axioms thermal_output_sheet
#print axioms thermal_output_history
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
