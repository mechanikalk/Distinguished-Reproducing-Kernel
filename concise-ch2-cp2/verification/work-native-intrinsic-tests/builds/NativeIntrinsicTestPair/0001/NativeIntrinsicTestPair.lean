import NativeIntrinsicTestConstruction
import NativeIntrinsicTestIncidence

/-! The additional dilation test is needed here to pass from measurements to the cubic compact-dual pair. The origin and second axis are not parameters of the reconstructed kernel. -/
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

def DualTests (Q : X → X → Prop) (e f o : X) :=
  PlaneTests Q e f o ∧ DilationTriple Q e

theorem dual_tests_start : DualTests Q e f o ↔ Start Q e f o := by
  have step (g : PlaneTests Q e f o) : DilationTriple Q e ↔ Start Q e f o := by
    have h := g.geometry
    have vA : RowGraph Q e f o (RowQuadrance Q e f o) := .inl fun _ _ _ => Iff.rfl
    exact (dilation_abelian h.spine h.anchor).trans
      ((reversal_scalar h vA).symm.trans (reversal_start h vA))
  refine ⟨fun ⟨g,t⟩ => (step g).mp t,fun s => ?_⟩
  have g := plane_tests (factor_geometry s)
  exact ⟨g,(step g).mpr s⟩

theorem dual_tests_datum :
    Datum K e f o ↔ DualTests (KernelEdges K) e f o ∧ Agree K (Dual (KernelEdges K) e true) := by
  refine datum_iff.trans ⟨?_,?_⟩
  · rintro ⟨p,a,c,k⟩
    exact ⟨⟨plane_tests (spine_geometry p a),(dilation_abelian p a).mpr c⟩,k⟩
  rintro ⟨⟨g,t⟩,k⟩
  have h := g.geometry
  exact ⟨h.spine,h.anchor,dilation_order h.spine h.anchor t,k⟩

theorem tests_reconstruct (g : DualTests Q e f o) :
    Reconstructs Q e f o (Dual Q e true) :=
  direct_dual.mpr ⟨dual_tests_start.mp g,fun _ _ _ => Iff.rfl⟩

theorem tests_pair (g : DualTests Q e f o) : Partners (Dual Q e true) (Dual Q e false) e f o :=
  let h := g.1.geometry
  regenerate h.spine h.anchor (dilation_order h.spine h.anchor g.2)
    (fun _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl)

theorem move_tests (g : DualTests Q e f o) (eq : Equivalent Q P) : DualTests P e f o := by
  have h := g.1.geometry
  have vA : RowGraph Q e f o (RowQuadrance Q e f o) := .inl fun _ _ _ => Iff.rfl
  obtain ⟨k,v⟩ := graph_along h vA eq
  exact dual_tests_start.mpr ((reversal_start k v).mp
    ((reversal_start h vA).mpr (dual_tests_start.mp g)))

theorem tests_exist : DualTests Q e f o ↔ ∃ K, Datum K e f o ∧ Equivalent Q (KernelEdges K) :=
  ⟨fun g => ⟨_,(tests_pair g).1,(tests_reconstruct g).both.1⟩,
    fun ⟨_,d,eq⟩ => move_tests (dual_tests_datum.mp d).1 eq.reverse⟩

theorem tests_unique (g : DualTests Q e f o) (d : Datum K e i j)
    (eq : Equivalent Q (KernelEdges K)) :
    o=j ∧ Agree K (Dual Q e true) := by
  have k := (dual_tests_datum.mp d).2
  have h := (move_tests g eq).1.geometry
  have vA : RowGraph Q e f o (RowQuadrance Q e f o) := .inl fun _ _ _ => Iff.rfl
  obtain ⟨a,b⟩ := graph_along g.1.geometry vA eq
  have r := (reversal_start g.1.geometry vA).mpr (dual_tests_start.mp g)
  have m := reading_measures g.1.geometry vA r (graph_kernel g.1.geometry vA true).reverse
  have n := reading_measures a b r (graph_kernel a b true).reverse
  exact ⟨g.1.geometry.spine.pin ((eq.origin j).mpr d.spine.origin) |>.symm,fun x y z =>
    (k x y z).trans (measure_unique n m x y z)⟩

#print axioms DualTests
#print axioms dual_tests_start
#print axioms dual_tests_datum
#print axioms tests_reconstruct
#print axioms tests_pair
#print axioms move_tests
#print axioms tests_exist
#print axioms tests_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
