import HMReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a h k x y : X}
variable {α : Type} {I : α → Prop} {F : (α → X → Prop) → X → Prop}
variable {R : (α → X) → (α → X) → Prop} {φ ρ : α → X}
variable {N U V B₀ C₀ : (X × (α → X)) × (X × (α → X))}

/-- Two observed states agree against every successive test from N. -/
def HNBlind (Q : X → X → Prop) (e o : X) {α : Type}
    (F : (α → X → Prop) → X → Prop) (R : (α → X) → (α → X) → Prop)
    (N U V : (X × (α → X)) × (X × (α → X))) : Prop :=
  HOSpace Q e o F R U ∧ HOSpace Q e o F R V ∧
    ∀ Y, HMOrbit Q e o F R N Y → HMSame Q e o F U V Y

/-- Agreement on the orbit determines the reading of the input slot
    against this table. No response or eigenvalue occurs in the test. -/
def HNFirst (Q : X → X → Prop) (e o : X) {α : Type}
    (F : (α → X → Prop) → X → Prop) (R : (α → X) → (α → X) → Prop)
    (N : (X × (α → X)) × (X × (α → X))) (φ : α → X) : Prop :=
  ∀ U V, HNBlind Q e o F R N U V → ∀ a b,
    HTRead Q e o F (e,φ) U.1 a → HTRead Q e o F (e,φ) V.1 b → SameRow Q a b

/-- Move one step from both states to a successor of the test.
    That successor is already among the original tests. -/
theorem hn_blind_step (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (total : ∀ U, HOSpace Q e o F R U → ∃ V, HOAction Q e o F R U V)
    (seed : HOSpace Q e o F R N) (blind : HNBlind Q e o F R N U V)
    (ub : HOAction Q e o F R U B₀) (vc : HOAction Q e o F R V C₀) :
    HNBlind Q e o F R N B₀ C₀ := by
  refine ⟨ub.2.1,vc.2.1,?_⟩
  intro Y orbit x y bx cy
  obtain ⟨Z,yz⟩ := total Y (hm_seen seed orbit)
  have same := blind.2.2 Z (hm_step orbit yz)
  have read : HMRead Q e o F e U V Z :=
    fun _ _ uz vz => am_move w am_one_left am_refl am_refl (same _ _ uz vz)
  exact am_congr w am_one_left ((hm_shift w idx ub vc yz).mpr read x y bx cy) am_refl am_refl

#print axioms HNBlind
#print axioms HNFirst
#print axioms hn_blind_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
