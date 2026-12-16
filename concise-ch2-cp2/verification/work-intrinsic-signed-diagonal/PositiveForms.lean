import PositiveBase

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Positive
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power)

/-- The same operators used by the ordered product test have opposite
    adjoint signs on the two forms. The spatial terms use the recovered
    pairing, and code equality is agreement on all labels. -/
theorem positive_forms_adjoints (r : ReturnsAt K e f o) :
    let p := r.spine
    let A := polar_code_carrier (Links K) e
    let same := polar_code_eq (Q:=Links K) (e:=e)
    let neg := polar_code_neg p
    let time := fun x y : A × A × A => polar_code_mul p x.1 (polar_code_star p y.1)
    let P := fun x y : A × A × A => polar_code_add p (time x y) (ordered_h p x.2 y.2)
    let N := fun x y : A × A × A => polar_code_add p (time x y) (neg (ordered_h p x.2 y.2))
    let B := ordered_boost p
    let C := ordered_compact p
    ∀ v x y, same (P (B v x) y) (P x (B v y)) ∧
      same (P (C v x) y) (neg (P x (C v y))) ∧
      same (N (B v x) y) (neg (N x (B v y))) ∧
      same (N (C v x) y) (N x (C v y)) :=
  polar_code_dual r

#print axioms positive_forms_adjoints
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Positive
