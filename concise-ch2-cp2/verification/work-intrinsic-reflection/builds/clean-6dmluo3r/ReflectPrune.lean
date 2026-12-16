import MarkEntry

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l m j' p q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)
/- Reachability itself is a predicate on the old state space.
   A mark successor suffices to close it under the transition. -/
theorem prune {Z : Type} (init : Z) (next : Z → Z) (ho : Origin Q o)
    (more : ∀ j, Mark Q e j → ∃ k, Projective.plus Q e j e k) :
    ∃ (Y : Type) (z : Y) (step : Y → Y) (π : Y → Z),
      (∀ y, ∃ j, Projective.RecGraph Q e init (fun _ a b => next a=b) j (π y)) ∧
      ∀ j x, Projective.RecGraph Q e init (fun _ a b => next a=b) j x ↔
        ∃ y, Projective.RecGraph Q e z (fun _ a b => step a=b) j y ∧ π y=x := by
  let path := Projective.RecGraph Q e init (fun _ a b => next a=b)
  let Y := {x : Z // ∃ j, path j x}
  let z : Y := ⟨init,o,.zero ho⟩
  let step : Y → Y := fun y => ⟨next y.val,by
    obtain ⟨j,h⟩ := y.property
    obtain ⟨k,u⟩ := more j h.mark
    exact ⟨k,h.next u rfl⟩⟩
  let run := Projective.RecGraph Q e z (fun _ a b => step a=b)
  refine ⟨Y,z,step,Subtype.val,fun y => y.property,?_⟩
  intro j x
  constructor
  · intro h
    refine h.induction (fun k a => ∃ y : Y, run k y ∧ y.val=a)
      (fun _ base => ⟨z,.zero base,rfl⟩) ?_
    rintro _ _ _ _ _ ⟨y,prev,rfl⟩ add rfl
    exact ⟨step y,prev.next add rfl,rfl⟩
  rintro ⟨y,h,rfl⟩
  refine h.induction (fun k a => path k a.val) (fun _ base => .zero base) ?_
  rintro _ _ _ _ _ prev add rfl
  exact prev.next add rfl

#print axioms prune
end ReflectionTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
