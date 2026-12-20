import ThermalRetainedPeak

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

/-- Iterate only the observation above. This relation does not specify
    a physical time or a change of the underlying solution. -/
def RetentionAfter (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (U' : X → Prop) (n : X) (V' : X → Prop) : Prop :=
  ∀ F : X → (X → Prop) → Prop,
    (∀ i, SameRow Q i o → F i U') →
    (∀ i j W', F i W' → IntrinsicSum Q i e j →
      F j (RetainedRows Q e o K L W')) → F n V'

theorem thermal_retention_count {U' V' : X → Prop}
    (run : RetentionAfter Q e o K L U' n V') : rc_count Q e o n :=
  run (fun i _ => rc_count Q e o i)
    (fun _ iz => rc_null iz) (fun _ _ _ ci ij => rc_succ ci ij)

theorem thermal_retention_exists (K L : X → X → X → Prop) (U' : X → Prop)
    (cn : rc_count Q e o n) : ∃ V', RetentionAfter Q e o K L U' n V' := by
  refine rc_induct cn (fun i => ∃ V', RetentionAfter Q e o K L U' i V') ?_ ?_
  · exact fun i iz => ⟨U',fun _ start _ => start i iz⟩
  rintro i j _ ⟨V',run⟩ ij
  exact ⟨RetainedRows Q e o K L V',fun F start next =>
    next i j V' (run F start next) ij⟩

/-- The last observation is recoverable without a predecessor axiom. -/
theorem thermal_retention_cases {U' V' : X → Prop}
    (run : RetentionAfter Q e o K L U' n V') :
    (SameRow Q n o ∧ ∀ z, U' z ↔ V' z) ∨
      ∃ i W', RetentionAfter Q e o K L U' i W' ∧ IntrinsicSum Q i e n ∧
        ∀ z, RetainedRows Q e o K L W' z ↔ V' z := by
  let cases := fun j (Z' : X → Prop) => (SameRow Q j o ∧ ∀ z, U' z ↔ Z' z) ∨
    ∃ i W', RetentionAfter Q e o K L U' i W' ∧ IntrinsicSum Q i e j ∧
      ∀ z, RetainedRows Q e o K L W' z ↔ Z' z
  suffices out : RetentionAfter Q e o K L U' n V' ∧ cases n V' from out.2
  refine run (fun i W' => RetentionAfter Q e o K L U' i W' ∧ cases i W') ?_ ?_
  · exact fun i iz => ⟨fun _ start _ => start i iz,.inl ⟨iz,fun _ => Iff.rfl⟩⟩
  rintro i j W' ⟨prior,_⟩ ij
  exact ⟨fun F start next => next i j W' (prior F start next) ij,
    .inr ⟨i,W',prior,ij,fun _ => Iff.rfl⟩⟩

theorem thermal_retention_map {U' V' : X → Prop} (Q : X → X → Prop) (e o : X)
    (K L : X → X → X → Prop) (map : ∀ z, U' z → V' z) :
    ∀ z, RetainedRows Q e o K L U' z → RetainedRows Q e o K L V' z := by
  have send : ∀ z, MatchedRows Q e o K L U' z → MatchedRows Q e o K L V' z := by
    rintro z ⟨ball,x,i,ux,xi,zi⟩
    exact ⟨ball,x,i,map x ux,xi,zi⟩
  rintro z (uz|⟨x,y,ux,uy,hit⟩|⟨x,y,ux,uy,hit⟩)
  · exact .inl (map z uz)
  · exact .inr (.inl ⟨x,y,map x ux,map y uy,hit⟩)
  exact .inr (.inr ⟨x,y,send x ux,send y uy,hit⟩)

/-- Repetition is unique up to agreement on every input, including
    for different representatives of the same count. -/
theorem thermal_retention_unique (w : rw_marked Q e o f M D P) {U' V' : X → Prop}
    (run : RetentionAfter Q e o K L U' n V') :
    ∀ j W', RetentionAfter Q e o K L U' j W' → SameRow Q n j →
      ∀ z, V' z ↔ W' z := by
  let unique := fun i (Y' : X → Prop) => ∀ j W', RetentionAfter Q e o K L U' j W' →
    SameRow Q i j → ∀ z, Y' z ↔ W' z
  suffices out : rc_count Q e o n ∧ unique n V' from out.2
  refine run (fun i Y' => rc_count Q e o i ∧ unique i Y') ?_ ?_
  · intro i iz
    refine ⟨rc_null iz,?_⟩
    intro j W' other ij
    rcases thermal_retention_cases other with ⟨_,eq⟩|⟨k,_,prev,kj,_⟩
    · exact eq
    exact False.elim (roc_live w (thermal_retention_count prev) kj (am_trans (am_rev ij) iz))
  rintro i k Y' ⟨ci,ih⟩ ik
  refine ⟨rc_succ ci ik,?_⟩
  intro j W' other kj z
  rcases thermal_retention_cases other with ⟨jz,_⟩|⟨l,Z',prev,lj,eq⟩
  · exact False.elim (roc_live w ci ik (am_trans kj jz))
  have same := ih l Z' prev (rc_injective w ik lj kj)
  exact Iff.trans ⟨thermal_retention_map Q e o K L (fun u => (same u).mp) z,
    thermal_retention_map Q e o K L (fun u => (same u).mpr) z⟩ (eq z)

#print axioms RetentionAfter
#print axioms thermal_retention_count
#print axioms thermal_retention_exists
#print axioms thermal_retention_cases
#print axioms thermal_retention_map
#print axioms thermal_retention_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
