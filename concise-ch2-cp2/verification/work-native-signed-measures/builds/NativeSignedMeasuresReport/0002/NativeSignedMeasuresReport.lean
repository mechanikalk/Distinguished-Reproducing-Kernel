import NativeSignedMeasuresReturn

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

structure SignedMeasuresReport (Q : X → X → Prop) (e f i : X) : Prop where
  prior : StateSymmetryReport Q e f i
  test : ∀ b, State.Joint Q ↔ ∃ a k o, Tested Q a k o b
  origin : ∀ o b, Start Q e f o ↔
    WeakSketch Q e f o ∧ MeetCommute Q ∧ Projective.quadrance Q e b o o o
  unmarked : State.Joint Q ↔ ∃ a k o, let K := Relational.Build Q a k o
    SignedState Q a k o K ∧ SignedDecoder Q a k o K (Projective.quadrance Q a true) ∧
    SignedDecoder Q a k o K (Projective.spread Q a true)
  decoded : ∀ A : X → X → X → Prop, ReadsBack A →
    let Q := Flow.Contact A
    ∃ e f o, (∀ z, Flow.UnitMark A z ↔ z=e) ∧ Decodes Q e f o (Reconstitute A) A ∧
      (∀ sign x y q t, SignedRead A sign x y q t ↔ Projective.metric Q e sign x y q t) ∧
      (∀ x, (MissingDiagonal (NegativeQ A) x ↔ ContactUnit Q x) ∧
            (MissingDiagonal (NegativeT A) x ↔ ContactUnit Q x)) ∧
      (∀ x y, (∃ q t, SignedRead A false x y q t) ↔ FreePair Q x y)
  repeated : State.Joint Q ↔ ∀ P, Repeats Q P → Equivalent Q P ∧ SignedLaws P
  recover : Sweep Q e → ∀ K o, Origin Q o → Agree K (Dual Q e true) →
    let P := KernelEdges K
    SignedState P e f o K ∧ SignedLaws P ∧ ∀ W, Repeats P W → Equivalent P W ∧ SignedLaws W

theorem signedMeasures_report (h : Three Q e f i) : SignedMeasuresReport Q e f i := by
  have r := stateSymmetry_report h
  refine ⟨r,test_exists,fun _ => start_quadrance,State.joint_recovery,fun _ => ReadsBack.signed,
    signed_repeat,?_⟩
  intro s K o ho k
  obtain ⟨c,l,_⟩ := r.recover s K o ho k
  have a := State.joint_iff.mpr (laws_iff.mp l)
  exact ⟨State.signed_iff.mpr c.2.1,signed_laws.mpr a,signed_repeat.mp a⟩

#print axioms SignedMeasuresReport
#print axioms signedMeasures_report
end Concise.NativeIncidenceDiagram.LocalBook.Profile
