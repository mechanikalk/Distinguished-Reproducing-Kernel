import PolarSpectralProject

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

variable (law : ReturnsAt K e f o) (h : Cycle.OrthogonalOutputs K i j)
variable (gu : Grid (Links K) e f e j u) (gv : Grid (Links K) e f e i v)
include law h gu gv

theorem polar_spectral_total (x : X) :
    ∃ y, polar_spectral_project (Links K) e u v x y := by
  obtain ⟨_,_,y,z,sy,sz,sum,_⟩ := ray_split law h gu gv x
  exact ⟨y,_,_,z,sy,sz,sum⟩

theorem polar_spectral_unique
    (px : polar_spectral_project (Links K) e u v x y)
    (qx : polar_spectral_project (Links K) e u v x z) :
    SameRow (Links K) y z := by
  obtain ⟨_,_,_,_,_,_,_,_,single⟩ := ray_split law h gu gv x
  obtain ⟨_,_,_,sy,st,add⟩ := px
  obtain ⟨_,_,_,sz,sw,add'⟩ := qx
  obtain rfl := (single _ _ _ _ sy st add).1.trans (single _ _ _ _ sz sw add').1.symm
  obtain ⟨_,_,gy,gz⟩ := polar_spectral_equal_grid law.spine gu sy sz
  exact law.spine.labels gy gz

/-- Independent representatives still resolve the same original point.
    Every first component is perpendicular to every second component. -/
theorem polar_spectral_resolution
    (px : polar_spectral_project (Links K) e u v x y)
    (qx : polar_spectral_project (Links K) e v u x z) :
    IntrinsicSum (Links K) y z x ∧ Projective.pairing (Links K) e y z o := by
  have p := law.spine
  obtain ⟨_,_,t,sy,st,sum⟩ := px
  have qt : polar_spectral_project (Links K) e v u x t :=
    ⟨_,_,y,st,sy,polar_spectral_swap p sum⟩
  have row := polar_spectral_unique law (reversed law h) gv gu qt qx
  obtain ⟨_,_,_,sz,_⟩ := qx
  obtain ⟨_,_,_,_,_,_,gy,gt,l,r,gx⟩ := (p.incidence.intrinsic_sum p.moves _ _ _).mpr sum
  obtain ⟨_,_,gz⟩ := p.cover z
  obtain ⟨rfl,rfl⟩ := p.incidence.coords p.moves gt gz row
  exact ⟨(p.incidence.intrinsic_sum p.moves _ _ _).mp ⟨_,_,_,_,_,_,gy,gz,l,r,gx⟩,
    ray_orthogonal law h gu gv sy sz⟩

/-- Both projections are self-adjoint with respect to the recovered pairing. -/
theorem polar_spectral_self
    (px : polar_spectral_project (Links K) e u v x a)
    (py : polar_spectral_project (Links K) e u v y b) (t : X) :
    Projective.pairing (Links K) e a y t ↔ Projective.pairing (Links K) e x b t := by
  have p := law.spine
  obtain ⟨_,_,_,sa,sc,ac⟩ := px
  obtain ⟨_,_,_,sb,sd,bd⟩ := py
  have ad := ray_orthogonal law h gu gv sa sd
  have cb := square_zero_flip p (ray_orthogonal law h gu gv sb sc)
  obtain ⟨_,_,ab,_⟩ := pair_value p a b
  have zero := (Seed.moves p.incidence p.moves).plus_zero ab.1 p.origin
  have ay := add_second p bd ab ad zero
  have xb := add_first p ac ab cb zero
  exact ⟨fun r => pair_unique p ay r ▸ xb,fun r => pair_unique p xb r ▸ ay⟩

/-- Exchange interchanges the two complementary projectors. -/
theorem polar_spectral_exchange
    (px : polar_spectral_project (Links K) e u v x y)
    (hx : Cycle.Exchange (Links K) e f x a) (hy : Cycle.Exchange (Links K) e f y b) :
    polar_spectral_project (Links K) e v u a b := by
  have p := law.spine
  obtain ⟨_,_,z,sy,sz,sum⟩ := px
  obtain ⟨c,hz⟩ := Cycle.exchange_total p z
  obtain ⟨_,sb⟩ := exchange_line law h gu gv sy hy
  obtain ⟨_,sc⟩ := exchange_line law (reversed law h) gv gu sz hz
  exact ⟨_,_,c,sb,sc,(Cycle.exchange_add p hy hz hx).mp sum⟩

#print axioms polar_spectral_total
#print axioms polar_spectral_unique
#print axioms polar_spectral_resolution
#print axioms polar_spectral_self
#print axioms polar_spectral_exchange
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PolarSpectral
