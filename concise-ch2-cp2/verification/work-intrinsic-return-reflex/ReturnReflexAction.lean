import ReturnReflexRead


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}


variable {L : X → X → X → Prop}
variable {s n g : X}


variable {A B : X → X → X → X → Prop} {r q : X}

/-- Reproduce the joint action on the newly displaced point and
    each probe, keeping that probe stationary in the answer. -/
def rf_action (Q : X → X → Prop) (A : X → X → X → X → Prop) (x y w z : X) :=
  ∃ u, A x y w u ∧ rf_reproduce Q (A x y) u z

theorem rf_returns (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (r : rf_rule Q A) :
    rf_action Q A x y w z ↔ ev_relay Q x y w z := by
  apply Iff.trans _ (ev_relay_iff p anc).symm
  have m := rf_map p anc r x y
  constructor
  · rintro ⟨u,mw,back⟩
    obtain ⟨a,_,val,_⟩ := ev_uniform p ab m
    exact ⟨u,a,rf_force p anc r mw,form_follow p ((rf_readout p anc ab r).mp val),
      (rf_reproduce_iff p anc ab m val).mp back⟩
  rintro ⟨u,a,d,t,scale⟩
  obtain ⟨v,mv⟩ := rf_take r x y w
  have eq := rf_unique p anc r (rf_example p anc) mv d
  have val := (rf_readout p anc ab r).mpr (follow_form p t)
  exact ⟨v,mv,(rf_reproduce_iff p anc ab m val).mpr (same_input_scale p scale eq)⟩

/-- The same observation rule on the reference point reads out the
    comparison. Neither application names the dimension or a power. -/
def rf_value (Q : X → X → Prop) (A : X → X → X → X → Prop) (e x y z : X) :=
  rf_reproduce Q (rf_action Q A x y) e z

theorem rf_kernel (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (r : rf_rule Q A) : Agree (rf_value Q A e) (ev_kernel Q e) := by
  intro x y z
  apply Iff.trans _ (rf_unit p anc ab (ev_relay_pull p anc ab x y))
  exact ⟨fun h _ _ _ i j =>
    h ((rf_returns p anc ab r).mpr i) ((rf_returns p anc ab r).mpr j),
    fun h _ _ _ i j => h ((rf_returns p anc ab r).mp i) ((rf_returns p anc ab r).mp j)⟩

#print axioms rf_action
#print axioms rf_returns
#print axioms rf_value
#print axioms rf_kernel
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
