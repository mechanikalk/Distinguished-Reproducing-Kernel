import BranchSpanReturn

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

/-- Adding the same initial count to two lengths preserves and
    reflects their strict order. The positive gap is unchanged. -/
theorem branch_prefix_order (w : rw_marked Q e o f M D P) :
    ∀ i j k r s, rc_count Q e o i → rc_count Q e o j → rc_count Q e o k →
      IntrinsicSum Q i j r → IntrinsicSum Q i k s →
      (ro_less Q e o k j ↔ ro_less Q e o s r) := by
  intro i j k r s hi hj hk ij ik
  have hr := branch_add w hi hj ij
  have hs := branch_add w hi hk ik
  constructor
  · intro lt
    obtain ⟨a,ha,nz,ka⟩ := (roc_gap w hk hj).mp lt
    exact (roc_gap w hs hr).mpr ⟨a,ha,nz,an_swap w
      (az_rotate w (an_swap w ka) (an_swap w ik) (an_swap w ij))⟩
  intro lt
  obtain ⟨a,ha,nz,sa⟩ := (roc_gap w hs hr).mp lt
  obtain ⟨b,kb⟩ := (an_group w).reversible.toProbeSum.total k a
  have bj := (an_group w).cancel (az_rotate w ik kb sa) ij am_refl
  exact (roc_gap w hk hj).mpr ⟨a,ha,nz,(ag_rows w am_refl am_refl bj).mp kb⟩

#print axioms branch_prefix_order
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
