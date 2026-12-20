import ThermalPeriodReturn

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

/-- The same closed solution exhibits an actual return, positive
    contact energy and failure of a reset to the initial unit. -/
theorem thermal_period_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (r s k : X),
    Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧
    IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧ IntrinsicSum Q r s k ∧
    let H' := ReachedRows Q e o K L
    let unique := ∀ B' : X → Prop, (∃ x, B' x) → PairPass Q e o K L B' B' →
      ∀ z, B' z ↔ H' z
    H' e ∧ PairPass Q e o K L H' H' ∧
    (∀ V', PairPass Q e o K L H' V' → ∀ z, V' z ↔ H' z) ∧
    (∀ q, ¬ SingleBlank Q e o L H' q) ∧
    (∀ U', PairPass Q e o K L U' U' ↔ ∀ z, PairedOutputs Q e o K L U' z ↔ U' z) ∧
    (unique ↔ ∀ g, ro_positive Q e o g → ∃ n, rc_count Q e o n ∧ ro_less Q e o g n) ∧
    (unique ↔ ∀ g, ro_positive Q e o g →
      ∃ i C y, ContactEnergyAt Q e o K L r s k i C ∧ am_mul Q e o g C y ∧ ro_less Q e o y e) ∧
    (¬ PairPass Q e o K L (SameRow Q e) (SameRow Q e)) ∧
    (¬ PairPass Q e o K L H' (SameRow Q e)) ∧
    ∃ C, ContactEnergyAt Q e o K L r s k e C ∧ ro_positive Q e o C := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,solution,part,_⟩ := (thermal_period_return (polar_recover sol ee)).2 e ee
  obtain ⟨r,s,k,two,three,five,he,fixed,_,_,_,period,still,_,_,_,co,_,_,gain,_,no,reset,pos⟩ := part
  have loop := (period _).mpr fixed
  obtain ⟨stay,_,_,many,_⟩ := still _ loop
  exact ⟨X,Q,e,o,K,L,r,s,k,ee,origin,solution,two,three,five,he,loop,stay,many,period,
    co,gain,no,reset,pos⟩

#print axioms thermal_period_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
