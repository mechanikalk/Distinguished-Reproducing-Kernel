import ReturnHalfShort
import ReturnHalfCubeGap
import ReturnHalfBracket
import ReturnHalfColumns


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

/-- On a naturally bounded line the two actual unit columns share a
    value strictly inside each nondegenerate subinterval of [0,1].
    Bisection never assumes the existence of a cube root. -/
theorem hr_dense (h : rf_law Q e o) (s : Start Q e f o) (bound : hr_bounded Q e f)
    (oa : NormBelow Q e f o a) (ab : NormLess Q e a b) (be : NormBelow Q e f b e) :
    ∃ c, NormLess Q e a c ∧ NormLess Q e c b ∧
      (∃ l, Dual Q e true l e c) ∧ (∃ r, Dual Q e false r e c) := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  have test := norm_test p s.from_contact
  obtain ⟨d,sd,ad⟩ := lub_le s ab
  obtain ⟨W,path,cut⟩ := hr_bracket h s oa (norm_strict_left p s.from_contact ab be)
  have chain := dy_path_chain s path
  obtain ⟨x,y,r,z,t,⟨n,w⟩,xr,rr,zr,td⟩ := hr_short s bound chain (hr_gap_pos s ab ad)
  obtain ⟨u,l,v,c,xx,ux,yy,vy,la,ac⟩ := cut n x y w
  obtain ⟨ox,xy,ye⟩ := chain.2.1 x y ⟨n,w⟩
  have lt := (dy_valid s path w).2.2
  have le := (test _ _).mp xy
  have oy := norm_strict_right p s.from_contact ((test _ _).mp ox) lt
  have ix : dy_in Q e o e x := ⟨ox,(test _ _).mpr
    (norm_trans p s.from_contact le ((test _ _).mp ye))⟩
  have iy : dy_in Q e o e y := ⟨oy.1,ye⟩
  have sx := lub_cone s ((test _ _).mp ox)
  have fl := norm_square_fixed p (square_product p (unit_central (cx_ab s))
    ⟨x,x,hr_member s ix,xx⟩ sx ux)
  obtain ⟨k,lk⟩ := g.solve p.origin fl.1 (product_axis vy)
  have kt := hr_cube_gap s ix iy lt xr xx ux yy vy rr zr lk
  have kd := norm_strict_right p s.from_contact kt td
  have cb := (lim_plus s fl (norm_square_fixed p sd) lk ad la).2 kd
  exact ⟨c,ac,cb,hr_columns h s oy yy vy⟩

#print axioms hr_dense
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
