import ReturnBallSigns
import ReturnBallRecover


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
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


variable {L : X → X → X → Prop}
variable {s n g : X}


variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

/-- A single diagonal label v carries the scalar x with x³=2.
    It can be obtained on both genuine diagonals. -/
theorem bs_new_value (h : rf_law (Links K) e o) (s : Start (Links K) e f o)
    (r : ReturnsAt K e f o) (obs : rf_observe (Links K) e K L)
    (two : Plus (Links K) e f e e d) (hit : cb_target K e) :
    ∃ x a u v n b, NormBelow (Links K) e f o x ∧
      Times (Links K) e f x x a ∧ Times (Links K) e f a x d ∧
      Plus (Links K) e f x e u ∧ Cube (Links K) e u v ∧
      Plus (Links K) e f d e n ∧ Times (Links K) e f v x b ∧ Plus (Links K) e f v n b ∧
      ¬ Origin (Links K) v ∧ (∃ y, K y y v) ∧
      (∃ z, UnitInterior (Links K) z ∧ L z z v) := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  have fe := adjoint_unit p
  have se := lub_cone s (lub_le s (lub_unit_positive s))
  have sd := square_sum p s.from_contact se se two
  obtain ⟨j,k,jj,kj⟩ := (mc_output h s obs d).2.mp ((mc_two h s r obs two).2.2.mp hit)
  obtain ⟨x,a,ox,xx,ax⟩ := mc_abs_cube h s sd jj kj
  obtain ⟨u,xe⟩ := g.sum_exists p.origin (product_axes xx).1 fe.1
  have eu : NormBelow (Links K) e f e u := ⟨x,lub_cone s ox,g.commute p.origin xe⟩
  obtain ⟨v,uv⟩ := bs_cube p xe.1
  have ou := norm_strict_left p s.from_contact (lub_unit_positive s) eu
  have ex := (bs_neg_unit h s ox
    (show Cube (Links K) e x d from ⟨a,(p.incidence.projective_times p.moves _ _ _).mpr xx,
      (p.incidence.projective_times p.moves _ _ _).mpr ax⟩)).mpr (hr_raise s two)
  have ev := (bs_neg_unit h s (lub_le s ou) uv).mp
    (norm_strict_left p s.from_contact ex (lub_le s (hr_raise s xe)))
  have cv := (mc_output h s obs v).1.mpr ((bs_cube_read s v).mp ⟨u,uv⟩)
  have diag := (mc_diagonal h s obs (lub_le s ev)).mpr cv
  have ov := norm_strict_right p s.from_contact (lub_le s (lub_unit_positive s)) ev
  obtain ⟨n,three⟩ := g.sum_exists p.origin two.1 fe.1
  obtain ⟨b,vx⟩ := p.product (mc_right s fe (lub_le s ev)).1 (product_axes xx).1
  exact ⟨x,a,u,v,n,b,ox,xx,ax,xe,uv,three,vx,bs_recover s two three xx ax xe uv vx,
    lub_live s ov,diag,(pm_same_values h r obs v).mp diag⟩

#print axioms bs_new_value
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
