import NativeCellExact
import NativeCellFunction

/-! Start with a table alone. Compare observed labels only by how they interact with the two pencils in its own incidence relation. -/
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

def ReadsLike (Q : X → X → Prop) (e f : X) (K : X → X → X → Prop) (x y z : X) :=
  (∃ w, K x y w) ∧ ∀ w, K x y w → Same Q e z w ∧ Same Q f z w

def ReflectsCells (Q : X → X → Prop) (e f : X) (K : X → X → X → Prop) :=
  ∀ x y z, Recorded Q e f x y z → ReadsLike Q e f K x y z

def TestsItself (K : X → X → X → Prop) (e f o : X) :=
  let Q := KernelEdges K
  MotionCore Q e f o ∧ (∃ M, Slide Q f M ∧ M o e) ∧ ReflectsCells Q e f K

theorem TestsItself.spine (h : TestsItself K e f o) : Spine (KernelEdges K) e f o := by
  refine MotionSketch.spine ⟨h.1,h.2.1,?_⟩
  intro he
  have silent (x : X) : Origin (KernelEdges K) x := fun y q => h.1.active ⟨x,y,q⟩ he
  have same (x : X) : Same (KernelEdges K) e x e :=
    fun t _ => ⟨fun u => (silent x t u).elim,fun u => (he t u).elim⟩
  obtain ⟨_,_,_,resolve⟩ := h.1.read e
  have single (x : X) : x=e :=
    (resolve x (fun t _ _ => silent x t) (same x)).trans
      (resolve e (fun t _ _ => he t) (same e)).symm
  have i : Subtable (Recorded (KernelEdges K) e f) K := by
    intro x y z g
    obtain ⟨w,v⟩ := (h.2.2 _ _ _ g).1
    exact ((single w).trans (single z).symm) ▸ v
  exact (inclusion_spine h.1 h.2.1 i (fun _ _ v => v)).unit he

theorem comparison_pin (p : Spine Q e f o) (r : Recorded Q e f x y z)
    (a : Same Q e z w) (b : Same Q f z w) : z=w := by
  obtain ⟨_,_,_,_,g⟩ := r
  have rz := seed_radial p g
  have rw := (p.low w).mpr (fun t c => ((p.low z).mp rz t c).trans (b t c))
  exact p.axis_unique rz rw a

theorem TestsItself.outputs (h : TestsItself K e f o) (r : Recorded (KernelEdges K) e f x y z) :
    K x y z ∧ ∀ w, K x y w → z=w := by
  obtain ⟨⟨w,v⟩,m⟩ := h.2.2 _ _ _ r
  have g (u : X) (a : K x y u) := comparison_pin h.spine r (m u a).1 (m u a).2
  exact ⟨(g w v).symm ▸ v,g⟩

theorem tests_iff : TestsItself K e f o ↔ TableLaws K e f o := by
  constructor
  · intro h
    refine ⟨h.1,h.2.1,fun _ _ _ r => (h.outputs r).1,fun _ _ v => v,?_⟩
    rintro x y t ⟨z,g,v⟩ w b
    obtain ⟨u,r⟩ := recorded_total h.spine x y
    have m := (h.outputs r).2
    exact ((m z g).symm.trans (m w b)) ▸ v
  intro h
  refine ⟨h.1,h.2.1,fun x y z r => ⟨⟨_,h.2.2.1 _ _ _ r⟩,?_⟩⟩
  intro w b
  have a := cell_test_iff.mp h.2.2.2.2 x y z w (h.2.2.1 _ _ _ r) b
  exact ⟨fun t _ => a t,fun t _ => a t⟩

theorem tests_state : TestsItself K e f o ↔ ColumnState (KernelEdges K) e f o K :=
  tests_iff.trans (cells_iff.trans column_state.symm)

theorem tests_datum : TestsItself K e f o ↔ Datum K e f o :=
  tests_iff.trans (cells_iff.trans self_consistent)

theorem function_state {k : X → X → X} :
    FunctionTest k e f o ↔ ColumnState (KernelEdges (GraphOf k)) e f o (GraphOf k) :=
  function_test.trans (tests_iff.symm.trans tests_state)

#print axioms ReadsLike
#print axioms ReflectsCells
#print axioms TestsItself
#print axioms TestsItself.spine
#print axioms comparison_pin
#print axioms TestsItself.outputs
#print axioms tests_iff
#print axioms tests_state
#print axioms tests_datum
#print axioms function_state
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
