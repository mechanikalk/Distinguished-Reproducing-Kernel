import ReturnCoTest

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}

theorem co_radial (axis : pj_axis Q e o) (ne : e≠o)
    (al : Aligned Q e x) : Radial Q e x := by
  obtain ⟨z,r,row⟩ := al
  rcases r with rfl|miss
  · exact .inl (((axis _ (.inl rfl)).resolve_left ne).2 _ row).symm
  exact .inr fun ⟨w,ew,xw⟩ => miss ⟨w,ew,(row w).mpr xw⟩

/-- If an axis intersects every direction, the exceptional label lies
on every direction. No particular intersection point was required. -/
theorem co_common (axis : pj_axis Q e o)
    (meet : ∀ x, ∃ t, Radial Q e t ∧ Radial Q x t) (x : X) : Aligned Q x o := by
  have eo : Aligned Q e o := by
    obtain ⟨t,et,ot⟩ := meet o
    rcases axis _ et with rfl|⟨⟨_,_,p,ea⟩,_⟩
    · exact ⟨_,et,fun _ => Iff.rfl⟩
    exact total_aligned_flip ((p.1.2.2 ea o).mpr ⟨_,ot,fun _ => Iff.rfl⟩)
  obtain ⟨t,et,xt⟩ := meet x
  rcases axis _ et with rfl|⟨⟨_,_,p,ea⟩,_⟩
  · exact ⟨_,xt,fun _ => Iff.rfl⟩
  have xe := (p.1.2.2 ea x).mpr ⟨_,xt,fun _ => Iff.rfl⟩
  have ex := total_aligned_flip xe
  obtain ⟨b,rb,row⟩ := ex
  rcases axis _ rb with rfl|⟨⟨_,_,d,eb⟩,_⟩
  · exact total_aligned_flip ⟨_,.inl rfl,row⟩
  obtain ⟨c,rc,s⟩ := (d.1.2.2 eb o).mp (total_aligned_flip eo)
  exact total_aligned_flip ⟨c,rc,fun k => (s k).trans (row k)⟩

theorem co_only (axis : pj_axis Q e o) (ne : e≠o)
    (out : ¬ ∀ y, Aligned Q e y) (all : ∀ x, Aligned Q x a) : a=o := by
  rcases axis _ (co_radial axis ne (all e)) with eq|⟨⟨_,_,p,ea⟩,_⟩
  · exact eq
  exact (out fun y => total_aligned_flip ((p.1.2.2 ea y).mpr (all y))).elim

theorem co_fixed (sy : ∀ x y, Q x y → Q y x) (t : co_trials Q e o H) (ne : e≠o)
    (meet : ∀ x, ∃ t, Radial Q e t ∧ Radial Q x t) (d : Bridge Q Q D) :
    ∀ z, D o z → z=o := by
  intro z oz
  apply co_only (co_axis t) ne (co_outside sy t ne)
  intro x
  obtain ⟨y,yx⟩ := d.right x
  exact (ir_aligned d yx oz).mp (co_common (co_axis t) meet y)

#print axioms co_radial
#print axioms co_common
#print axioms co_only
#print axioms co_fixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
