import ReturnCorChart
import ReturnCorUnique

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

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

variable {Z : Type} {P : Z → Z → Prop} {i' j' o' : Z}
variable {G : X → Z → Prop} {H : Y → Z → Prop}


variable {W : X → Y → Prop} {z₁ z₂ u₁ v₁ w₁ x₁ y₁ r₁ : X}
variable {z₁' z₂' u₁' v₁' w₁' x₁' y₁' r₁' j'₁ : Y}
/-- Every raw input presents such a chart. Any two presentations, even
    of different inputs, have exactly one arithmetic comparison on the
    generated self-adjoint scalars. The order and incidence agree too. -/
theorem cor_from_return (proof : Concise.ContactInput.datum Q) :
    (∃ (Y : Type) (R : Y → Y → Prop) (E F O : Y), cor_chart Q R E F O) ∧
    ∀ (Y : Type) (R : Y → Y → Prop) (E F O : Y), cor_chart Q R E F O →
      ∀ (Z : Type) (P : Z → Z → Prop) (i j z : Z), Start P i j z → cor_roots P i j →
        let W := cor_graph R E F O P i j z
        ge_match R E F O P i j z W ∧ W E i ∧ W O z ∧
        (∀ {x a b}, W x a → W x b → a=b) ∧ (∀ {x y a}, W x a → W y a → x=y) ∧
        (∀ {x y a b}, W x a → W y b →
          (R x y ↔ P a b) ∧ (NormBelow R E F x y ↔ NormBelow P i j a b)) ∧
        ∀ T, ge_match R E F O P i j z T → ∀ x y, W x y ↔ T x y :=
  ⟨cor_present proof,fun _ _ _ _ _ a _ _ _ _ _ b c => cor_unique a.2.1 a.1 c b⟩

theorem cor_two_inputs (a : Concise.ContactInput.datum Q) (b : Concise.ContactInput.datum R) :
    ∃ (Z : Type) (P : Z → Z → Prop) (i j z : Z) (U : Type) (S : U → U → Prop) (u v w : U),
      cor_chart Q P i j z ∧ cor_chart R S u v w ∧
      ge_match P i j z S u v w (cor_graph P i j z S u v w) ∧
      ∀ T, ge_match P i j z S u v w T → ∀ x y, cor_graph P i j z S u v w x y ↔ T x y := by
  obtain ⟨Z,P,i,j,z,s⟩ := cor_present a
  obtain ⟨U,S,u,v,w,t⟩ := cor_present b
  obtain ⟨m,_,_,_,_,_,agree⟩ := (cor_from_return a).2 Z P i j z s U S u v w t.1 t.2.1
  exact ⟨Z,P,i,j,z,U,S,u,v,w,s,t,m,agree⟩

#print axioms cor_from_return
#print axioms cor_two_inputs
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
