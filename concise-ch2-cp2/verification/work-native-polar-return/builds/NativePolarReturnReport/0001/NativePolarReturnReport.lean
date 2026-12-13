import NativePolarReturnReturn

/-! The solution carries its incidence reconstruction and arithmetic laws. Each implication keeps its hypotheses. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed Direction
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l m : X}

open Generation Continuity AreaLaw OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open OrbitPlane.Polar.Reproduction.Paired
open OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance

open OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational

open OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection
open OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

structure PolarReturnReport (Q : X → X → Prop) (e f i : X) : Prop where
  prior : SignedMeasuresReport Q e f i
  tests : ∀ a k o, SlideTest Q a k o ↔ CornerTest Q a k o
  unmarked : Reproducing Q ↔ ∃ a k o, let K := Relational.Build Q a k o
    ReturnedState Q a k o K ∧ RecoversReturn Q a k o K (Projective.quadrance Q a true) ∧
    RecoversReturn Q a k o K (Projective.spread Q a true)
  repeated : Reproducing Q ↔ ∀ P, Repeats Q P → Equivalent Q P ∧ PolarLaws P ∧
    ∀ a k o x y, ReturnGraph Q a k o x y ↔ ReturnGraph P a k o x y
  recover : Sweep Q e → ∀ K o, Origin Q o → Agree K (Dual Q e true) →
    let P := KernelEdges K
    ReturnedState P e f o K ∧ PolarLaws P ∧ ∀ W, Repeats P W → Equivalent P W ∧ PolarLaws W ∧
      ∀ a k u x y, ReturnGraph P a k u x y ↔ ReturnGraph W a k u x y

theorem polarReturn_report (h : Three Q e f i) : PolarReturnReport Q e f i := by
  have r := signedMeasures_report h
  refine ⟨r,fun _ _ _ => slide_test_iff.trans corner_test_iff.symm,
    reproducing_recovery,polar_repeat,?_⟩
  intro s K o ho k
  obtain ⟨c,l,_⟩ := r.recover s K o ho k
  have a := reproducing_iff.mpr (signed_laws.mp l)
  exact ⟨returned_iff.mpr (State.signed_iff.mp c),polar_laws.mpr a,polar_repeat.mp a⟩

#print axioms PolarReturnReport
#print axioms polarReturn_report
end Concise.NativeIncidenceDiagram.LocalBook.Profile
