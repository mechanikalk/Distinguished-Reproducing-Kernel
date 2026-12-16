import PolarSpectralPolarity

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

/-- A label-preserving transport carries scalar multiples with
    the original coefficient, even when it moves the marked axes. -/
theorem polar_spectral_carry_scale (law : ReturnsAt K e f o) (tr : Transport K D)
    (dx : D x a) (dy : D y b) (sc : ProjectiveScale (Links K) e i x y) :
    ProjectiveScale (Links K) e i a b := by
  have p := law.spine
  have probes := (law.source.transport_probes D).mp tr
  obtain ⟨c,ac⟩ := scale_full p sc.1 a
  have same : SameRow (Links K) c b := by
    intro w
    obtain ⟨z,dz⟩ := tr.2.1 w
    obtain ⟨_,_,xz,_⟩ := pair_value p x z
    obtain ⟨_,prod⟩ := p.product sc.1 xz.1
    have aw := (probe_pair p (probes.2.2 dx dz) _).mp xz
    have bw := (probe_pair p (probes.2.2 dy dz) _).mp (scale_pairing_left p sc xz prod)
    exact (pair_hit p (scale_pairing_left p ac aw prod)).trans (pair_hit p bw).symm
  obtain ⟨ri,_,_,m,d,g,row⟩ := ac
  exact ⟨ri,_,_,m,d,g,fun t => (row t).trans (same t)⟩

/-- Every transport of the original table commuting with the spatial
    turn preserves each of its spectral lines individually. -/
theorem polar_spectral_carry_line (law : ReturnsAt K e f o) (tr : Transport K D)
    (comm : ∀ x y a b, D x a → D y b → Cycle.Plane (Links K) e f o x y →
      Cycle.Plane (Links K) e f o a b)
    (h : Cycle.OrthogonalOutputs K i j) (gu : Grid (Links K) e f e j u)
    (dx : D x a) (sx : ProjectiveScale (Links K) e t u x) :
    ∃ k, ProjectiveScale (Links K) e k u a := by
  obtain ⟨y,xy,sc⟩ := (ray_line law h gu x).mpr ⟨_,sx⟩
  obtain ⟨b,dy⟩ := tr.1 y
  exact (ray_line law h gu a).mp
    ⟨b,comm x y a b dx dy xy,polar_spectral_carry_scale law tr dx dy sc⟩

/-- The spectral resolution commutes with the entire centralizer of
    the spatial turn in the exact table symmetries. -/
theorem polar_spectral_centralizer (law : ReturnsAt K e f o) (tr : Transport K D)
    (comm : ∀ x y a b, D x a → D y b → Cycle.Plane (Links K) e f o x y →
      Cycle.Plane (Links K) e f o a b)
    (h : Cycle.OrthogonalOutputs K i j) (gu : Grid (Links K) e f e j u)
    (gv : Grid (Links K) e f e i v) (dx : D x a) (dy : D y b)
    (px : polar_spectral_project (Links K) e u v x y) :
    polar_spectral_project (Links K) e u v a b := by
  obtain ⟨_,_,z,sy,sz,sum⟩ := px
  obtain ⟨c,dz⟩ := tr.1 z
  obtain ⟨_,sb⟩ := polar_spectral_carry_line law tr comm h gu dy sy
  obtain ⟨_,sc⟩ := polar_spectral_carry_line law tr comm (reversed law h) gv dz sz
  exact ⟨_,_,c,sb,sc,push_sum (Transport.links tr) dy dz dx sum⟩

#print axioms polar_spectral_carry_scale
#print axioms polar_spectral_carry_line
#print axioms polar_spectral_centralizer
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PolarSpectral
