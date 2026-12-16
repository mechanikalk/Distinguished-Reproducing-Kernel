import LocalEntry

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


/-- The full one-point table meets every local condition except
    the existence of two distinct points. The initial scan already
    finishes. Its only point has a loop and cannot be an origin. -/
theorem lg_trivial :
    let K := fun (_ _ _ : Unit) => True
    (¬ ∃ a b : Unit, a≠b) ∧ (∀ x, ∃ z, K x () z) ∧ OrbitEquation K () () () ∧
      lg_repeat K () () ∧ lg_near K () ∧ lr_first K () () ∧
      ¬ ∃ e f o, ReturnsAt K e f o := by
  intro K
  have one (a b : Unit) : a=b := by
    cases a
    cases b
    rfl
  have hit (x y : Unit) : Links K x y := .inl ⟨(),(),True.intro,fun _ => True.intro⟩
  have pair : SymmetryPairing K () () () () :=
    ⟨.inl rfl,fun _ _ _ _ _ _ _ => ⟨fun _ => hit _ _,fun _ => hit _ _⟩⟩
  have slide : Slide (Links K) () Eq := by
    refine ⟨⟨fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩,?_⟩,?_⟩
    · rintro _ _ _ _ _ _ rfl rfl
      exact Iff.rfl
    rintro _ _ rfl
    exact fun _ _ => Iff.rfl
  have step : JointEntry K () () () () () () := ⟨(),Eq,pair,slide,rfl,rfl⟩
  have stop : JointStop K () () () () := by
    refine ⟨(),Transport K,(),fun _ init _ => init,?_,fun _ => Iff.rfl⟩
    intro D _ x y _
    exact ⟨fun _ => ⟨fun _ => hit _ _,fun _ => hit _ _⟩,fun ne => ne (one x y)⟩
  have read : JointRead K () () () () () () :=
    ⟨⟨(),pair⟩,⟨(),pair⟩,(),(),(),step,stop,step,fun _ start _ => start⟩
  have c : Coupled K Eq := by
    refine ⟨fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩,?_⟩
    rintro _ _ _ _ rfl rfl _ _ _
    exact Iff.rfl
  have loc := (local_of_swap (show RawSwap K () () from ⟨Eq,c,rfl,rfl⟩)).2
  refine ⟨?_,fun _ => ⟨(),True.intro⟩,?_,fun x _ => .inl (one x ()),?_,
    fun x z _ => loc x z,?_⟩
  · rintro ⟨a,b,ne⟩
    exact ne (one a b)
  · intro x y z
    cases x
    cases y
    cases z
    exact ⟨fun _ => ⟨(),(),chain_at_self K () () (),chain_at_self K () () (),read⟩,
      fun _ => True.intro⟩
  · intro x _
    exact ⟨x,Eq,c,rfl,x,.inl (one () x),fun _ => Iff.rfl⟩
  rintro ⟨e,f,o,r⟩
  exact r.1.2.1 o (hit o o)

#print axioms lg_trivial
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
