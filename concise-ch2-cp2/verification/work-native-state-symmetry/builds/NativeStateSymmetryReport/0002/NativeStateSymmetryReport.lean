import NativeStateSymmetryRepeat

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

structure StateSymmetryReport (Q : X → X → Prop) (e f i : X) : Prop where
  prior : RelationalFrameReport Q e f i
  stabilizer : ∀ K : X → X → X → Prop, Relational.Fits K →
    ∃ a, Relational.Pointed (KernelEdges K) a ∧ (∀ z, UnitRow K z ↔ z=a) ∧
      (∀ D, Bridge (KernelEdges K) (KernelEdges K) D →
        (Reindexes K D → Fixes D a) ∧ (Reindexes (Residue K) D ↔ Fixes D a))
  raw : ∀ K : X → X → X → Prop, ReturnsAll K ↔ ProjectiveBalance.Recovered K
  unmarked : Admissible Q ↔ ∃ a b o, CompleteState Q a b o (Relational.Build Q a b o) ∧
    ∀ g i j L, CompleteState Q g i j L → ∃ D, CoherentMove D Q Q a g (Relational.Build Q a b o) L
  distinguish : ∀ P g D, Relational.Pointed Q e → Relational.Pointed P g →
    ¬ Corresponds D (Projective.quadrance Q e true) (Projective.spread P g true)
  readings : ∀ A : X → X → X → Prop, ReadsBack A →
    Admissible (Flow.Contact A) ∧ ∃ a b o, (∀ z, Flow.UnitMark A z ↔ z=a) ∧
      Decodes (Flow.Contact A) a b o (Reconstitute A) A
  repeated : Admissible Q ↔ ∀ P, Repeats Q P → Equivalent Q P ∧ ReturnLaws P
  recover : Sweep Q e → ∀ K o, Origin Q o → Agree K (Dual Q e true) →
    let P := KernelEdges K
    CompleteState P e f o K ∧ ReturnLaws P ∧ ∀ W, Repeats P W → Equivalent P W ∧ ReturnLaws W

theorem stateSymmetry_report (h : Three Q e f i) : StateSymmetryReport Q e f i := by
  have r := relationalFrame_report h
  refine ⟨r,?_,fun _ => returns_all_iff,unmarked_iff,fun _ _ _ => channel_no_swap,
    fun _ => ReadsBack.recovers,repeat_iff,?_⟩
  · intro K t
    obtain ⟨_,p,a,u,_⟩ := visible_unit t
    exact ⟨_,p,a,u⟩
  intro s K o ho k
  have d := generates_iff.mp (r.recover s K o ho k).1
  have a := State.solution_iff.mpr ⟨_,_,_,_,datum_table d⟩
  exact ⟨complete_iff.mpr (datum_table d),laws_iff.mpr a,repeat_iff.mp a⟩

#print axioms StateSymmetryReport
#print axioms stateSymmetry_report
end Concise.NativeIncidenceDiagram.LocalBook.Profile
