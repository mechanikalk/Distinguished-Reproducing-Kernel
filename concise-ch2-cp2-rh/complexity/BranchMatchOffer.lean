import BranchMatchDouble

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q M D P R S T : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c d n t u v x y z : X}

variable {A B U V W : X → X → Prop} {i j k m : X}
variable {F G H : (X → X → Prop) → Prop} {l p q h : X}
variable {Y Z C E : X → X → Prop}

/-- Enlarge a schedule using just the generators of
    the same comparison. Every original offer gives the doubled
    successor in the enlarged schedule. -/
theorem branch_match_offer (w : rw_marked Q e o f M D P) :
    let oneBudget := fun (_ : X) k h => SameRow Q k e ∧ SameRow Q h e
    let combinedBudget := fun (B C : X → X → X → Prop) (n k h : X) =>
      ∃ i j a b, rc_count Q e o i ∧ rc_count Q e o j ∧ rc_count Q e o a ∧ rc_count Q e o b ∧
        B n i j ∧ C n a b ∧ IntrinsicSum Q i a k ∧ IntrinsicSum Q j b h
    let generated := fun (L : (X → X → X → Prop) → Prop) B =>
      ∀ P : (X → X → X → Prop) → Prop, P oneBudget → (∀ A, L A → P A) →
        (∀ A C, P A → P C → P (combinedBudget A C)) → P B
    let twiceNext := fun B => combinedBudget (combinedBudget B oneBudget) (combinedBudget B oneBudget)
    ∀ L B, generated L B →
      generated L (twiceNext B) ∧
      ∀ n k h, rc_count Q e o k → rc_count Q e o h → B n k h →
        ∃ a m z, IntrinsicSum Q k e a ∧ IntrinsicSum Q a a m ∧
          rc_count Q e o m ∧ rc_count Q e o z ∧ twiceNext B n m z := by
  intro oneBudget combinedBudget generated twiceNext
  intro L B gen
  constructor
  · intro P unit each add
    have next := add B oneBudget (gen P unit each add) unit
    exact add _ _ next next
  intro n k h hk hh offer
  have plus := (an_group w).reversible.toProbeSum
  have he : rc_count Q e o e := rc_succ (rc_null am_refl) ((plus.zero (ra_origin w) e).1)
  obtain ⟨a,ka⟩ := plus.total k e
  obtain ⟨b,hb⟩ := plus.total h e
  obtain ⟨m,aa⟩ := plus.total a a
  obtain ⟨z,bb⟩ := plus.total b b
  have ha := rc_succ hk ka
  have hc := rc_succ hh hb
  have next : combinedBudget B oneBudget n a b :=
    ⟨k,h,e,e,hk,hh,he,he,offer,⟨am_refl,am_refl⟩,ka,hb⟩
  exact ⟨a,m,z,ka,aa,branch_add w ha ha aa,branch_add w hc hc bb,
    a,b,a,b,ha,hc,ha,hc,next,next,aa,bb⟩

#print axioms branch_match_offer
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
