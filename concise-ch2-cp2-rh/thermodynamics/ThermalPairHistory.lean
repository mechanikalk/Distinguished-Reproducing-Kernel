import ThermalPairLeast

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

/-- Iterate just the two matched tables, starting with the unit. -/
def PairedAfter (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (n : X) (V' : X → Prop) : Prop :=
  ∀ F : X → (X → Prop) → Prop,
    (∀ i, SameRow Q i o → F i (SameRow Q e)) →
    (∀ i j W', F i W' → IntrinsicSum Q i e j →
      F j (PairedOutputs Q e o K L W')) → F n V'

theorem thermal_pair_after (K L : X → X → X → Prop) (cn : rc_count Q e o n) :
    ∃ V', PairedAfter Q e o K L n V' := by
  refine rc_induct cn (fun i => ∃ V', PairedAfter Q e o K L i V') ?_ ?_
  · exact fun i iz => ⟨SameRow Q e,fun _ start _ => start i iz⟩
  rintro i j _ ⟨V',run⟩ ij
  exact ⟨PairedOutputs Q e o K L V',fun F start next => next i j V' (run F start next) ij⟩

theorem thermal_pair_keep (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {U' : X → Prop} (run : PairedAfter Q e o K L n U') :
    (∀ z, SameRow Q e z → U' z) ∧ (∀ z, U' z → PairedOutputs Q e o K L U' z) := by
  refine run (fun _ V' => (∀ z, SameRow Q e z → V' z) ∧
    ∀ z, V' z → PairedOutputs Q e o K L V' z) ?_ ?_
  · exact fun _ _ => ⟨fun _ h => h,thermal_pair_unit w kc lp (U':=SameRow Q e) (x:=e) am_refl⟩
  rintro i j V' ⟨start,keep⟩ _
  exact ⟨fun z hz => keep z (start z hz),thermal_pair_map Q e o K L keep⟩

/-- Adding contact outputs at each step affects only blank names.
    The next paired cells agree exactly. -/
theorem thermal_pair_history (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {U' : X → Prop} (run : PairedAfter Q e o K L n U') :
    ∃ V', OutputAfter Q e o K L n V' ∧
      (∀ z, (V' z ∨ SameRow Q o z) ↔ (U' z ∨ SameRow Q o z)) ∧
      ∀ z, PairedOutputs Q e o K L V' z ↔ PairedOutputs Q e o K L U' z := by
  let together := fun i (A' : X → Prop) => ∃ B', OutputAfter Q e o K L i B' ∧
    ∀ z, (B' z ∨ SameRow Q o z) ↔ (A' z ∨ SameRow Q o z)
  have same : together n U' := by
    refine run together ?_ ?_
    · exact fun i iz => ⟨SameRow Q e,fun _ start _ => start i iz,fun _ => Iff.rfl⟩
    rintro i j A' ⟨B',past,agree⟩ ij
    have beginB := (thermal_output_keep w ee kc lp past).1
    have pair := (thermal_output_independent w ee kc lp beginB agree).1
    refine ⟨CellOutputs Q e o K L B',fun F start next => next i j B' (past F start next) ij,?_⟩
    intro z
    have full := thermal_output_contact w ee kc lp (beginB e am_refl) z
    have step := full.trans (show (_ ∨ SameRow Q o z) ↔ (_ ∨ SameRow Q o z) from
      ⟨Or.imp (pair z).mp (fun h => h),Or.imp (pair z).mpr (fun h => h)⟩)
    exact ⟨fun h => h.elim step.mp Or.inr,fun h => .inl (step.mpr h)⟩
  obtain ⟨V',out,agree⟩ := same
  exact ⟨V',out,agree,(thermal_output_independent w ee kc lp
    (thermal_output_keep w ee kc lp out).1 agree).1⟩

#print axioms PairedAfter
#print axioms thermal_pair_after
#print axioms thermal_pair_keep
#print axioms thermal_pair_history
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
