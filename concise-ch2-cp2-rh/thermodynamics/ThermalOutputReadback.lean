import ThermalOutputHistory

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

/-- Even changing every name of the blank in an input has no
    effect on the two tables of paired outputs. -/
theorem thermal_output_independent (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {U' V' : X → Prop} (unit : ∀ z, SameRow Q e z → U' z)
    (same : ∀ z, (U' z ∨ SameRow Q o z) ↔ (V' z ∨ SameRow Q o z)) :
    (∀ z, PairedOutputs Q e o K L U' z ↔ PairedOutputs Q e o K L V' z) ∧
    ∀ z, CellOutputs Q e o K L U' z ↔ PairedOutputs Q e o K L V' z ∨ L e e z := by
  have vu : ∀ z, SameRow Q e z → V' z := by
    intro z ez
    exact ((same z).mp (.inl (unit z ez))).resolve_right
      (fun oz => am_one_live w (am_trans ez (am_rev oz)))
  have pair : ∀ z, PairedOutputs Q e o K L U' z ↔ PairedOutputs Q e o K L V' z :=
    fun z => ⟨thermal_remove_empty w kc lp vu (fun a ha => (same a).mp (.inl ha)) z,
      thermal_remove_empty w kc lp unit (fun a ha => (same a).mpr (.inl ha)) z⟩
  refine ⟨pair,?_⟩
  intro z
  have pole := ((thermal_contact_cell w ee kc lp).2 e e).1.mpr ee
  refine (thermal_output_contact w ee kc lp (unit e am_refl) z).trans ?_
  constructor
  · rintro (p|oz)
    · exact .inl ((pair z).mp p)
    exact .inr ((lp _ _ _).mpr ((ac_move w am_refl am_refl oz).2 ((lp _ _ _).mp pole)))
  rintro (p|lz)
  · exact .inl ((pair z).mpr p)
  exact .inr ((partner_entries w lp).2.1 e e o z pole lz)

/-- Every retained history can be read back by cells alone. At
    each strictly positive count even omitting the blank from all
    the inputs still produces all nonblank rows of the next stage. -/
theorem thermal_output_readback (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {W' : X → Prop} (run : RetentionAfter Q e o K L (SameRow Q o) j W')
    (nj : IntrinsicSum Q n e j) (cn : rc_count Q e o n) :
    ∃ U', OutputAfter Q e o K L n U' ∧
      (∀ z, W' z ↔ U' z ∨ SameRow Q o z) ∧
      (∀ z, RetainedRows Q e o K L W' z ↔ CellOutputs Q e o K L U' z) ∧
      ∀ V' : X → Prop, (∀ z, W' z ↔ V' z ∨ SameRow Q o z) →
        ∀ z, RetainedRows Q e o K L W' z ↔ PairedOutputs Q e o K L V' z ∨ L e e z := by
  obtain ⟨U',trial⟩ := thermal_output_after K L cn
  obtain ⟨b,Y',nb,prev,cover,_⟩ := thermal_output_history w ee kc lp trial
  have agrees := thermal_retention_unique w run b Y' prev ((an_group w).single nj nb)
  have seen := fun z => (agrees z).trans (cover z)
  obtain ⟨unit,keep⟩ := thermal_output_keep w ee kc lp trial
  have read := thermal_output_sheet w ee kc lp unit keep seen
  refine ⟨U',trial,seen,read,?_⟩
  intro V' names z
  exact (read z).trans ((thermal_output_independent w ee kc lp unit
    (fun a => (seen a).symm.trans (names a))).2 z)

#print axioms thermal_output_independent
#print axioms thermal_output_readback
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
