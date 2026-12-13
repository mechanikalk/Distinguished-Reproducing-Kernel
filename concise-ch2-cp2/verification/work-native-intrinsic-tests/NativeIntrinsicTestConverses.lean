import NativeIntrinsicTestTests
import NativeIntrinsicTestTriple

/-! The intrinsic conditions are necessary for every geometric graph, with the same marks. A triple of comparison probes controls reversal independently of the earlier conditions. -/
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

theorem mutually_presented (h : FactorGeometry Q e f o) (vA : RowGraph Q e f o A) :
    Equivalent Q (Mutual A) := by
  have k := detected_exact h vA
  exact fun x y => ⟨fun t => ⟨(k x y).mpr t,(k y x).mpr (h.spine.symmetric t)⟩,
    fun t => (k x y).mp t.1⟩

theorem graph_along (h : FactorGeometry Q e f o) (vA : RowGraph Q e f o A)
    (g : Equivalent Q P) : FactorGeometry P e f o ∧ RowGraph P e f o A := by
  have k := spine_geometry (spine_under g h.spine) (anchor_under g h.anchor)
  have eq (x y q t : X) : RowMeasure Q e f o x y q t ↔ RowMeasure P e f o x y q t :=
    (h.arithmetic.compact x y q t).trans
      ((g.metric e true x y q t).trans (k.arithmetic.compact x y q t).symm)
  exact ⟨k,vA.imp (fun v x y z => (v x y z).trans (exists_congr fun _ => eq x y z _))
    (fun v x y z => (v x y z).trans (exists_congr fun _ => eq x y _ z))⟩

theorem graph_tests (h : FactorGeometry Q e f o) (vA : RowGraph Q e f o A) :
    ReadingTests A e f o := by
  obtain ⟨g,v⟩ := graph_along h vA (mutually_presented h vA)
  have p := g.spine
  obtain ⟨a,b⟩ := ray_observe g v
  refine ⟨(centre_iff g v o).mpr rfl,?_,p.thin,two_sections p,?_,a,b⟩
  · obtain ⟨_,r,z,_,add,hit⟩ := g.anchor
    exact ⟨r,(test_iff g v r e).mpr ⟨(half_iff p _ _).mpr (p.pin z ▸ add),hit⟩⟩
  obtain ⟨_,d,ef,fe,fix⟩ := axes_swap p g.anchor
  refine ⟨⟨_,form_to_reading g v d,ef,fe,fix⟩,?_⟩
  intro x _
  obtain ⟨_,_,m,l,r,_⟩ := axes_move p g.anchor x
  exact ⟨_,_,form_to_reading g v m,l,(p.low _).mp r⟩

theorem reading_tests_iff : ReadingTests A e f o ↔ PresentedReading A e f o :=
  ⟨fun g => graph_along g.geometry g.graph (detected_exact g.geometry g.graph).reverse,
   fun v => graph_tests v.1 v.2⟩

theorem triple_reversal (g : ReadingTests A e f o) :
    TestTriple A e ↔ ReversibleReading A :=
  (triple_abelian g.geometry g.graph).trans (reversal_scalar g.geometry g.graph).symm

theorem triple_complete :
    ReadingTests A e f o ∧ TestTriple A e ↔ CompleteReading A e f o :=
  ⟨fun h => ⟨reading_tests_iff.mp h.1,(triple_reversal h.1).mp h.2⟩,
    fun h => let g := reading_tests_iff.mpr h.1; ⟨g,(triple_reversal g).mpr h.2⟩⟩

#print axioms mutually_presented
#print axioms graph_along
#print axioms graph_tests
#print axioms reading_tests_iff
#print axioms triple_reversal
#print axioms triple_complete
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
