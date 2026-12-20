import ThermalPairedReturn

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

/-- In the closed example the first pairing misses the blank,
    the third contains it, and both reproduce the unit. -/
theorem thermal_paired_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop),
      Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧
      let U' := SameRow Q e
      let F := PairedOutputs Q e o K L
      let H' := ReachedRows Q e o K L
      F U' e ∧ (¬ F U' o) ∧
      (∃ u v t x y, MatchedRows Q e o K L (F U') u ∧ MatchedRows Q e o K L (F U') v ∧
        MatchedRows Q e o K L (F U') t ∧ L u v x ∧ L u t y ∧ K x y o) ∧
      F (F (F U')) o ∧ F (F (F U')) e ∧
      H' e ∧ (∀ z, F H' z ↔ H' z) ∧
      (∃ n A', PairedAfter Q e o K L n A' ∧ A' e) ∧
      ∃ d t, F U' d ∧ TableLabels K L t ∧ LabelMate K L e d t ∧
        ¬ ∃ a, U' a ∧ LabelMate K L e a t := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,solution,part,_⟩ := (thermal_paired_return (polar_recover sol ee)).2 e ee
  obtain ⟨_,_,_,_,_,_,unit,miss,third,he,fixed,_,seen,_,all⟩ := part
  obtain ⟨hit,zero,_⟩ := third (SameRow Q e) am_refl
  have base : PairedAfter Q e o K L o (SameRow Q e) := fun _ start _ => start o am_refl
  obtain ⟨_,⟨keep,_,_,_,d,_,_,t,_,_,_,_,_,_,high,_,_,label,dt,none⟩,_⟩ := all _ _ base
  have start := keep e am_refl
  have again := unit _ ⟨e,start⟩ e am_refl
  exact ⟨X,Q,e,o,K,L,ee,origin,solution,start,miss,hit,zero o am_refl,
    unit _ ⟨e,again⟩ e am_refl,he,fixed,(seen e).mp he,d,t,high.1,label,dt,none⟩

#print axioms thermal_paired_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
