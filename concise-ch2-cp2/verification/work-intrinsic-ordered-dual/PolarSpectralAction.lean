import PolarSpectralSplit

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PolarSpectral
open Seed Direction Generation Continuity AreaLaw
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Radial Plus Times Grid Origin)
open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open PencilMoves (product_axis zero_axis)
open Release RayCycle RowsTurn
open NativeIncidenceDiagram (Area)

variable {X : Type} {K : X → X → X → Prop} {e f o : X}
variable {D H T : X → X → Prop}
variable {Q : X → X → Prop} {a b c d i j k t u v w x y z : X}
variable {r s m n l g : X}

/-- Every image of an eigenrow carries the same scalar. -/
theorem polar_spectral_eigen (law : ReturnsAt K e f o) (h : Cycle.OrthogonalOutputs K i j)
    (gu : Grid (Links K) e f e j u) (sx : ProjectiveScale (Links K) e a u x)
    (xy : Cycle.Plane (Links K) e f o x y) :
    ProjectiveScale (Links K) e i x y ∧ ∃ b, ProjectiveScale (Links K) e b u y := by
  have p := law.spine
  obtain ⟨z,xz,ri,_,_,m,d,g,row⟩ := (ray_line law h gu x).mpr ⟨_,sx⟩
  have same := (Cycle.plane_bridge p).same_row xz xy
  have sc : ProjectiveScale (Links K) e i x y :=
    ⟨ri,_,_,m,d,g,fun t => (row t).trans (same t)⟩
  obtain ⟨w,yw⟩ := Cycle.plane_total p y
  exact ⟨sc,(ray_line law h gu y).mp ⟨w,yw,Cycle.plane_scale p xy yw sc⟩⟩

variable (law : ReturnsAt K e f o) (h : Cycle.OrthogonalOutputs K i j)
variable (gu : Grid (Links K) e f e j u) (gv : Grid (Links K) e f e i v)
include law h gu gv

/-- The turn commutes with both projectors, and acts by the
    corresponding phase on each component of the resolution. -/
theorem polar_spectral_commute
    (px : polar_spectral_project (Links K) e u v x y)
    (tx : Cycle.Plane (Links K) e f o x a) (ty : Cycle.Plane (Links K) e f o y b) :
    polar_spectral_project (Links K) e u v a b ∧ ProjectiveScale (Links K) e i y b := by
  have p := law.spine
  obtain ⟨_,_,z,sy,sz,sum⟩ := px
  obtain ⟨c,tz⟩ := Cycle.plane_total p z
  obtain ⟨sb,_,ub⟩ := polar_spectral_eigen law h gu sy ty
  obtain ⟨_,_,vc⟩ := polar_spectral_eigen law (reversed law h) gv sz tz
  exact ⟨⟨_,_,c,ub,vc,Cycle.plane_add p ty tz tx sum⟩,sb⟩

theorem polar_spectral_add
    (px : polar_spectral_project (Links K) e u v x a)
    (py : polar_spectral_project (Links K) e u v y b)
    (pz : polar_spectral_project (Links K) e u v z c)
    (s : IntrinsicSum (Links K) x y z) (t : IntrinsicSum (Links K) a b d) :
    SameRow (Links K) c d := by
  have p := law.spine
  intro w
  obtain ⟨l,pw⟩ := polar_spectral_total law h gu gv w
  obtain ⟨_,_,aw,_⟩ := pair_value p a w
  obtain ⟨_,_,bw,_⟩ := pair_value p b w
  obtain ⟨_,add⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin aw.1 bw.1
  have zl := add_first p s ((polar_spectral_self law h gu gv px pw _).mp aw) ((polar_spectral_self law h gu gv py pw _).mp bw) add
  exact (pair_hit p ((polar_spectral_self law h gu gv pz pw _).mpr zl)).trans (pair_hit p (add_first p t aw bw add)).symm

theorem polar_spectral_scale
    (px : polar_spectral_project (Links K) e u v x a)
    (py : polar_spectral_project (Links K) e u v y b)
    (s : ProjectiveScale (Links K) e t x y) (k : ProjectiveScale (Links K) e t a d) :
    SameRow (Links K) b d := by
  have p := law.spine
  intro w
  obtain ⟨l,pw⟩ := polar_spectral_total law h gu gv w
  obtain ⟨_,_,aw,_⟩ := pair_value p a w
  obtain ⟨_,mul⟩ := p.product s.1 aw.1
  have xl := (polar_spectral_self law h gu gv px pw _).mp aw
  have yl := scale_pairing_left p s xl mul
  exact (pair_hit p ((polar_spectral_self law h gu gv py pw _).mpr yl)).trans
    (pair_hit p (scale_pairing_left p k aw mul)).symm

#print axioms polar_spectral_eigen
#print axioms polar_spectral_commute
#print axioms polar_spectral_add
#print axioms polar_spectral_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PolarSpectral
