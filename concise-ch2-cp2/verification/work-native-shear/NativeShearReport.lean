import NativeShearReturn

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


structure ShearReport (Q : X → X → Prop) (e f i : X) : Prop where
  prior : PolarReturnReport Q e f i
  unmarked : AdmitsPair Q ↔ ∃ a k o, ColumnState Q a k o (Recorded Q a k)
  repeated : AdmitsPair Q ↔ ∀ P, ColumnSteps Q P → Equivalent Q P ∧ ShearLaws P ∧
    ∀ a k o K, Reconstructs Q a k o K → ColumnState P a k o K
  walk : ∀ a k o K, Reconstructs Q a k o K → Agree K (Walk (Mask Q a o) a k o)
  independence : ∀ a k o A B, MotionCore Q a k o → (∃ M, Slide Q k M ∧ M o a) →
    ReturnsPair Q a k o A → ReturnsPair Q a k o B →
      Agree (ValueFrom Q a k A) (ValueFrom Q a k B)
  boundary : ∀ a k o, Replays Q a k o →
    ∃ A, let K := ValueFrom Q a k A
      StablePair Q a k A ∧ FeedsBack Q a o K ∧ Equivalent Q (KernelEdges K) ∧
      ¬ State.Separates Q a o K ∧ ¬ Agree K (Recorded Q a k) ∧ ¬ Reconstructs Q a k o K
  recover : Sweep Q e → ∀ K o, Origin Q o → Agree K (Dual Q e true) →
    let P := KernelEdges K
    ColumnState P e f o K ∧ ShearLaws P ∧ ∀ W, ColumnSteps P W → Equivalent P W ∧ ShearLaws W ∧
      ∀ a k u J, Reconstructs P a k u J → ColumnState W a k u J

theorem shear_report (h : Three Q e f i) : ShearReport Q e f i := by
  have r := polarReturn_report h
  refine ⟨r,unmarked_columns,shear_repeat,fun _ _ _ _ => reconstructs_walk,
    fun _ _ _ _ _ => independent_pair,fun _ _ _ => missing_condition,?_⟩
  intro s K o ho k
  obtain ⟨c,l,_⟩ := r.recover s K o ho k
  have a := State.admits_iff.mpr (polar_laws.mp l)
  exact ⟨shear_state.mpr (returned_iff.mp c),shear_laws.mpr a,shear_repeat.mp a⟩

#print axioms ShearReport
#print axioms shear_report
end Concise.NativeIncidenceDiagram.LocalBook.Profile
