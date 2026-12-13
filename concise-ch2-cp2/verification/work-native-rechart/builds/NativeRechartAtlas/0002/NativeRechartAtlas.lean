import NativeRechartExterior

/-! Read a projective chart by shifting the column index of an incidence row. The point and the transported directions obey the same implicit equation at orders zero and one. -/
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

def OffsetAt (Q : X → X → Prop) (e f o y v w : X) :=
  PointShift Q o y v w ∧
    (Radial Q e y → ∃ M, AlongPencil Q f M ∧ M o y ∧ M v w)

def RowChart (Q : X → X → Prop) (e f o x y u : X) :=
  ∀ w, ∃ v, OffsetAt Q e f o y v w ∧ (Q x w ↔ Q u v)

def ChartValue (Q : X → X → Prop) (e o x y u : X) :=
  ∃ a b, ReadPair Q e o u y a ∧ PointScale Q e o a x b ∧ PointShift Q o u b x

def ChartVector (Q : X → X → Prop) (e o x y u w z : X) :=
  ∃ a b c d t, ReadPair Q e o w y a ∧ PointScale Q e o a x b ∧ PointShift Q o w b c ∧
    ReadPair Q e o u y d ∧ PointScale Q e o d z t ∧ PointShift Q o c t z

def FiniteChart (Q : X → X → Prop) (e f o x y u : X) :=
  RowChart Q e f o x y u ∧ ChartValue Q e o x y u

def ChartTable (Q : X → X → Prop) (e f o x y z : X) :=
  ((¬ ∃ u, FiniteChart Q e f o x y u) ∧ Exterior Q e f o o o z) ∨
    ∃ u s t, FiniteChart Q e f o x y u ∧ ChartVector Q e o x y u e s ∧
      ChartVector Q e o x y u f t ∧ Exterior Q e f o s t z

theorem offset_at (p : Spine Q e f o) (y v w : X) :
    OffsetAt Q e f o y v w ↔ IntrinsicSum Q y v w := by
  refine ⟨fun h => (point_shift p _ _ _).mp h.1,fun t => ⟨(point_shift p _ _ _).mpr t,?_⟩⟩
  intro ry
  have h := sum_laws p
  exact ⟨_,slide_relation (natural_shift h p.upright ((p.low _).mp ry)),
    (h.reversible.zero p.origin y).2,t⟩

#print axioms OffsetAt
#print axioms RowChart
#print axioms ChartValue
#print axioms ChartVector
#print axioms FiniteChart
#print axioms ChartTable
#print axioms offset_at
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
