import HYAccount
import HYHit
import HYSeed

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}
variable {α : Type} {I : α → Prop} {F : (α → X → Prop) → X → Prop}
variable {R : (α → X) → (α → X) → Prop} {φ ρ : α → X}
variable {N U V W B C E Y Z : (X × (α → X)) × (X × (α → X))}
variable {A A' B' : X × (α → X)}
variable {S : X → Prop} {G : (X → X → Prop) → X → Prop}

/-- Test arbitrary proportionality on the measured modes. If it holds
    there, does it hold on every column determined by the orbit? -/
def HYSpans (Q : X → X → Prop) (e o : X) {α : Type} (F : (α → X → Prop) → X → Prop)
    (R : (α → X) → (α → X) → Prop) (N : (X × (α → X)) × (X × (α → X))) (S : X → Prop) : Prop :=
  ∀ a U V, HOSpace Q e o F R U → HOSpace Q e o F R V → Aligned Q e a →
    HYTests Q e o F R N S a U V → ∀ Y, HMCore Q e o F R N Y → HMRead Q e o F a U V Y

/-- The sum and the seed agree against each selected mode. If these
    tests suffice, they therefore agree against each other and themselves.
    In reverse use adjoint transfer to propagate the tests from the seed. -/
theorem hy_span (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (total : ∀ U, HOSpace Q e o F R U → ∃ V, HOAction Q e o F R U V)
    (seed : HOSpace Q e o F R N) (list : HYList Q e o S G k)
    (account : HYAccount Q e o I F R N S G k d) :
    HYSpans Q e o F R N S ↔ SameRow Q k d := by
  obtain ⟨_,W,_,_,_,whole,_,ww,wn,_,_,_,_,_,_,criterion,_⟩ := account
  have rw := whole.1.1
  refine ⟨?_,?_⟩
  · intro spans
    have tests : HYTests Q e o F R N S e W N :=
      fun _ sh _ _ ev => hy_hit w idx seed list whole sh ev
    have result := spans e W N rw seed am_unit tests
    obtain ⟨_,nw⟩ := ht_pair_total w idx (ho_valid seed) (ho_valid rw)
    obtain ⟨_,nn⟩ := ht_pair_total w idx (ho_valid seed) (ho_valid seed)
    have atW := result W whole.1 _ _ ww nw
    have atN := result N (hm_seed_core seed) _ _ wn nn
    exact criterion.mp (hm_two_tests w idx ww nn wn nw
      (am_congr w am_one_left atW am_refl am_refl) (am_congr w atN am_one_left am_refl am_refl))
  intro kd a U V ru rv ra tests Y core
  exact hy_orbit w idx total
    (fun _ _ _ => hy_seed w idx list.1 whole (criterion.mpr kd) seed) ru rv ra tests core

#print axioms HYSpans
#print axioms hy_span
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
