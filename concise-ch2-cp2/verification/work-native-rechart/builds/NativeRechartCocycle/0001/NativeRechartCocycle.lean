import NativeRechartKernel
import NativeRechartCompose
import NativeRechartProduct
import NativeRechartMultiply

/-! Two successive translations compose in the shifted rows. The corresponding comparison labels multiply. -/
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

def ChartCocycle (Q : X → X → Prop) (e f o : X) (K : X → X → X → Prop) :=
  ∀ {x y u v w a b c}, RowChart Q e f o x y u → PointShift Q o y v w →
    K x y a → K u v b → K x w c → CentreMul Q e f o a b c

theorem chart_cocycle (t : ChartTest Q e f o) :
    ChartCocycle Q e f o (ChartVolume Q e f o) := by
  intro x y u v w a b c r d g l k
  have p := t.1.spine
  have h := chart_dual t.start
  obtain ⟨_,m,m'⟩ := (h _ _ _).mp g
  obtain ⟨_,n,n'⟩ := (h _ _ _).mp l
  obtain ⟨_,j,j'⟩ := (h _ _ _).mp k
  have b := chart_form_product p t.1.anchor r ((point_shift p _ _ _).mp d) m n j
  exact (motion_product p _ _ _).mpr
    (cube_product p ((commute_abelian p).mp t.start.2.1) b m' n' j')

theorem chart_unit (t : ChartTest Q e f o) (x : X) :
    ChartVolume Q e f o x o e :=
  (chart_dual t.start _ _ _).mpr (compact_at_origin t.1.spine x).2

theorem opposite_shift (p : Spine Q e f o) (g : PointShift Q o y v o) :
    PointShift Q o v y o := by
  have l := sum_laws p
  obtain ⟨w,h⟩ := l.reversible.total v y
  have s := l.comm h ((point_shift p _ _ _).mp g)
  exact (point_shift p _ _ _).mpr
    (p.pin (x:=w) (fun _ k => p.origin _ ((s _).mp k)) ▸ h)

theorem chart_inverse (t : ChartTest Q e f o) (r : RowChart Q e f o x y u)
    (g : PointShift Q o y v o) (k : ChartVolume Q e f o x y a)
    (l : ChartVolume Q e f o u v b) :
    CentreMul Q e f o a b e ∧ CentreMul Q e f o b a e := by
  have p := t.1.spine
  have back := chart_undo p r ((point_shift p _ _ _).mp g)
  exact ⟨chart_cocycle t r g k l (chart_unit t x),
    chart_cocycle t back (opposite_shift p g) l k (chart_unit t u)⟩

theorem chart_companion (p : Spine Q e f o) (c : PointShift Q o y v o) (x u : X) :
    RowChart Q e f o u y x ↔ RowChart Q e f o x v u :=
  ⟨fun d => chart_undo p d ((point_shift p _ _ _).mp c),
    fun d => chart_undo p d ((point_shift p _ _ _).mp (opposite_shift p c))⟩

#print axioms ChartCocycle
#print axioms chart_cocycle
#print axioms chart_unit
#print axioms opposite_shift
#print axioms chart_inverse
#print axioms chart_companion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
