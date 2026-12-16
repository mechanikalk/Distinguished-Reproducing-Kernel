import NativeIntrinsicTestState

/-! Construct the compact kernel and its partner from incidence alone. Starting from either measurement, the same incidence, both signs and the arithmetic are recovered. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

theorem tests_solution (g : DualTests Q e f o) (vA : RowGraph Q e f o A) :
    IntrinsicSolution A (Dual Q e true) e f o ∧ Agree (GraphKernel A false) (Dual Q e false) := by
  have h := g.1.geometry
  have v := reading_complete h vA ((reversal_start h vA).mpr (dual_tests_start.mp g))
  exact ⟨intrinsic_solution.mpr (graph_solution v (fun x y z => (graph_kernel h vA true x y z).symm)),
    graph_kernel h vA false⟩

theorem projective_bootstrap (g : DualTests Q e f o) :
    PlaneRecovery Q e f o ∧ Partners (Dual Q e true) (Dual Q e false) e f o ∧
    IntrinsicSolution (RowQuadrance Q e f o) (Dual Q e true) e f o ∧
    IntrinsicSolution (RowSpread Q e f o) (Dual Q e true) e f o ∧
    (∀ A, RowGraph Q e f o A → Agree (GraphKernel A false) (Dual Q e false)) ∧
    ∀ K i j, Datum K e i j → Equivalent Q (KernelEdges K) → o=j ∧ Agree K (Dual Q e true) :=
  ⟨plane_recovery g.1,tests_pair g,(tests_solution g (.inl fun _ _ _ => Iff.rfl)).1,
   (tests_solution g (.inr fun _ _ _ => Iff.rfl)).1,fun _ v => (tests_solution g v).2,
   fun _ _ _ => tests_unique g⟩

theorem datum_geometry :
    Datum K e f o ↔ ∃ Q, DualTests Q e f o ∧ Agree K (Dual Q e true) := by
  refine ⟨fun d => ⟨_,dual_tests_datum.mp d⟩,?_⟩
  rintro ⟨Q,g,k⟩
  have h := g.1.geometry
  exact (regenerate h.spine h.anchor (dilation_order h.spine h.anchor g.2) k
    (fun _ _ _ => Iff.rfl)).1

#print axioms tests_solution
#print axioms projective_bootstrap
#print axioms datum_geometry
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
