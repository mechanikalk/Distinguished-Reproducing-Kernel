import ReturnBisectBase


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

/-- Divide the positive displacement from a to b by the doubled unit.
    Equal successive displacements force this same half, even when
    the competing midpoint has no prescribed order or adjoint. -/
theorem dy_middle (s : Start Q e f o) (fa : Adjoint Q e f a a)
    (fb : Adjoint Q e f b b) (ab : NormLess Q e a b) :
    ∃ m, dy_mid Q e a b m ∧ Adjoint Q e f m m ∧ NormLess Q e a m ∧ NormLess Q e m b ∧
      ∀ t, dy_mid Q e a b t → t=m := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  have se := lub_cone s (lub_le s (lub_unit_positive s))
  have re := (adjoint_unit p).1
  obtain ⟨u,ee⟩ := g.sum_exists p.origin re re
  have su := square_sum p s.from_contact se se ee
  have nu := exterior_live p se ee
  obtain ⟨r,sr,ar⟩ := lub_le s ab
  obtain ⟨d,rd,ud,_⟩ := p.divide_left ee.1 nu (norm_fixed_gap p fa fb ar).1
  have sd := square_remove p (unit_central (cx_ab s)) su nu ud sr
  have nd := (live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr ud)
    ((norm_strict p ar).mp ab.2)).2
  have dd := p.right_dist ee (p.unit_left rd) (p.unit_left rd) ud
  obtain ⟨m,ad⟩ := g.sum_exists p.origin fa.1 rd
  obtain ⟨_,add⟩ := g.sum_exists p.origin ad.1 rd
  have md : Plus Q e f m d b := p.plus_assoc ad dd add ar ▸ add
  refine ⟨m,⟨d,(p.incidence.projective_plus p.moves _ _ _).mpr ad,
      (p.incidence.projective_plus p.moves _ _ _).mpr md⟩,
    fa.add p (norm_square_fixed p sd) ad ad,
    lub_lt s ⟨d,sd,ad⟩ ((norm_strict p ad).mpr nd),
    lub_lt s ⟨d,sd,md⟩ ((norm_strict p md).mpr nd),?_⟩
  rintro t ⟨y,ay,ty⟩
  have ry := ay.2.1
  have left := (p.incidence.projective_plus p.moves _ _ _).mp ay
  have right := (p.incidence.projective_plus p.moves _ _ _).mp ty
  obtain ⟨w,yy⟩ := g.sum_exists p.origin ry ry
  obtain ⟨_,aw⟩ := g.sum_exists p.origin fa.1 yy.1
  have wr := g.cancel p.origin (p.plus_assoc left yy right aw ▸ aw : Plus Q e f a w b) ar
  have yd := cx_hua_double p (wr ▸ yy : Plus Q e f y y r) dd
  exact g.single p.origin (yd ▸ left) ad

/-- Every interval along a path retains distinct self-adjoint endpoints. -/
theorem dy_valid (s : Start Q e f o) {W : Nat → X → X → Prop}
    (p : dy_path Q e o W) {n : Nat} (d : W n a b) :
    Adjoint Q e f a a ∧ Adjoint Q e f b b ∧ NormLess Q e a b := by
  induction n generalizing a b with
  | zero =>
    obtain ⟨_,_,_,only⟩ := p.2.1 0
    obtain ⟨rfl,rfl⟩ := only o e p.1
    obtain ⟨rfl,rfl⟩ := only a b d
    exact ⟨adjoint_zero s.1.spine,adjoint_unit s.1.spine,lub_unit_positive s⟩
  | succ n ih =>
    obtain ⟨u,v,uv,_⟩ := p.2.1 n
    obtain ⟨fu,fv,lt⟩ := ih uv
    obtain ⟨_,_,fm,um,mv,only⟩ := dy_middle s fu fv lt
    obtain ⟨t,mid,side⟩ := p.2.2 n u v a b uv d
    obtain rfl := only t mid
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨fu,fm,um⟩
    exact ⟨fm,fv,mv⟩

#print axioms dy_middle
#print axioms dy_valid
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
