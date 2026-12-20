import ThermalPairBlank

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

/-- Any nonempty collection closed under the two tables already
    contains every reached row. Applying the two tables to the
    least such collection gives precisely that collection back. -/
theorem thermal_pair_least (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    let F := PairedOutputs Q e o K L
    let H' := ReachedRows Q e o K L
    H' e ∧ (∀ z, F H' z ↔ H' z) ∧
    ∀ U' : X → Prop, (∃ x, U' x) → (∀ z, F U' z → U' z) → ∀ z, H' z → U' z := by
  intro F H'
  have least : ∀ U' : X → Prop, (∃ x, U' x) → (∀ z, F U' z → U' z) → ∀ z, H' z → U' z := by
    rintro U' ⟨x,ux⟩ closed
    have unit := closed e (thermal_pair_unit w kc lp ux e am_refl)
    have zero := (thermal_pair_blank w ee kc lp unit).2
    have one := thermal_pair_map Q e o K L closed
    have two := thermal_pair_map Q e o K L one
    refine thermal_reached_least (fun z oz => closed z (one z (two z (zero z oz)))) ?_
    rintro z (old|new)
    · exact old
    exact closed z new
  obtain ⟨start,fixed⟩ := thermal_reached_fixed w K L
  have sub : ∀ z, F H' z → H' z := fun z fz => (fixed z).mp (.inr fz)
  have unit := thermal_pair_unit w kc lp (start o am_refl) e am_refl
  have back := least (F H') ⟨e,unit⟩ (thermal_pair_map Q e o K L sub)
  exact ⟨sub e unit,fun z => ⟨sub z,back z⟩,least⟩

/-- On any input with a unit, three rounds of the two tables
    alone agree pointwise with three rounds including contacts. -/
theorem thermal_pair_agree (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {U' : X → Prop} (unit : U' e) :
    let F := PairedOutputs Q e o K L
    let C' := CellOutputs Q e o K L
    ∀ z, F (F (F U')) z ↔ C' (C' (C' U')) z := by
  intro F C'
  have next : ∀ A' B' : X → Prop, (∀ z, SameRow Q e z → A' z) →
      (∀ z, B' z ↔ A' z ∨ SameRow Q o z) →
      ∀ z, C' B' z ↔ F A' z ∨ SameRow Q o z := by
    intro A' B' start before z
    have ae := start e am_refl
    have be := (before e).mpr (.inl ae)
    have same : ∀ y, (A' y ∨ SameRow Q o y) ↔ (B' y ∨ SameRow Q o y) := by
      intro y
      refine ⟨fun h => .inl ((before y).mpr h),?_⟩
      rintro (h|h)
      · exact (before y).mp h
      exact .inr h
    have pair := (thermal_output_independent w ee kc lp start same).1 z
    exact (thermal_output_contact w ee kc lp be z).trans
      ⟨Or.imp pair.mpr (fun h => h),Or.imp pair.mp (fun h => h)⟩
  have start := thermal_pair_unit w kc lp unit
  have one := thermal_output_contact w ee kc lp unit
  have two := next _ _ start one
  have three := next _ _ (thermal_pair_unit w kc lp (start e am_refl)) two
  have blank := (thermal_pair_blank w ee kc lp unit).2
  intro z
  exact ⟨fun h => (three z).mpr (.inl h),
    fun h => ((three z).mp h).elim (fun hz => hz) (blank z)⟩

#print axioms thermal_pair_least
#print axioms thermal_pair_agree
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
