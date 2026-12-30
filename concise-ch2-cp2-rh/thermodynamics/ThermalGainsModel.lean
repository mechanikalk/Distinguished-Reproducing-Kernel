import ThermalGainsReturn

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

/-- The closed solution realizes both sides of the shell test.
    The unit gain succeeds and remains successful. The equivalence
    for arbitrary gains does not assert that counts are cofinal. -/
theorem thermal_gains_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (r s k : X),
    Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧
    IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧ IntrinsicSum Q r s k ∧
    let energy := ContactEnergyAt Q e o K L r s k
    let cofinal := ∀ g, ro_positive Q e o g → ∃ n, rc_count Q e o n ∧ ro_less Q e o g n
    let passed := fun g => ∃ i C y, energy i C ∧ am_mul Q e o g C y ∧ ro_less Q e o y e
    let settled := fun g => ∃ n, rc_count Q e o n ∧ (¬ SameRow Q n o) ∧
      ∀ i, rc_count Q e o i → RadialLe Q e o n i →
        ∀ C, energy i C → ∃ y, am_mul Q e o g C y ∧ ro_less Q e o y e
    ((∀ x, ¬ SameRow Q x o → ColdVanishes Q e o K x) ↔ cofinal) ∧
    (cofinal ↔ ∀ g, ro_positive Q e o g → passed g) ∧
    (cofinal ↔ ∀ g, ro_positive Q e o g → settled g) ∧
    passed e ∧ settled e ∧
    (∃ C, energy e C ∧ ro_positive Q e o C) ∧
    (∃ q v i C, hs_read Q e o true e e e o q v ∧ energy i C ∧ ro_less Q e o C q) ∧
    ∃ q v, hs_read Q e o true e o e o q v ∧ ¬ ∃ i C, energy i C ∧ ro_less Q e o C q := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,solution,part,_⟩ := (thermal_gains_return (polar_recover sol ee)).2 e ee
  obtain ⟨r,s,k,two,three,five,existsAt,_,data,gains,measure,compare,allCold,once,late,
    ce,pe,cr,er,survive,cold⟩ := part
  obtain ⟨C,first⟩ := existsAt e ce pe.2
  obtain ⟨q,v,read⟩ := measure e
  obtain ⟨a,b,test⟩ := measure o
  obtain ⟨i,B,obs,small⟩ := (compare e q v read).1.mp cold
  exact ⟨X,Q,e,o,K,L,r,s,k,ee,origin,solution,two,three,five,allCold,once,late,
    (gains e pe).1.mp ⟨r,cr,er⟩,(gains e pe).2.mp ⟨r,cr,er⟩,
    ⟨C,first,(data e C first).2.2⟩,⟨q,v,i,B,read,obs,small⟩,
    a,b,test,fun hit => survive ((compare o a b test).1.mpr hit)⟩

#print axioms thermal_gains_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
