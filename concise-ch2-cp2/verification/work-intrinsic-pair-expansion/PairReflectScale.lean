import PairReflectReturn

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


open NativeIncidencePlane (Corner)

/-- A change of the second mark along its line preserves exactly
    which readings agree in the second direction. -/
theorem px_height (p : Spine Q e f o) (gi : Grid Q e f o d i) (ni : ¬ Origin Q i)
    (x y : X) : Same Q i x y ↔ Same Q f x y :=
  (p.aligned_probe p.upright ni ((p.vertical i).mp gi.2.2.1) x y).symm

theorem px_corner (p : Spine Q e f o) (gi : Grid Q e f o d i) (ni : ¬ Origin Q i)
    (k : X) : Corner Q e i k ↔ Grid Q e f e d k := by
  have same := px_height p gi ni i k
  constructor
  · rintro ⟨h,v⟩
    obtain ⟨a,b,g⟩ := p.cover k
    have ea := p.axis_unique (.inl rfl) g.1 (link h (flip g.2.2.1))
    have db := p.incidence.second p.moves gi g (same.mp v)
    subst a
    subst b
    exact g
  exact fun g => ⟨g.2.2.1,same.mpr (p.incidence.height gi g)⟩

/-- The second coordinate acquires exactly one factor of d.
    This follows directly from the radial definition of multiplication. -/
theorem px_grid (p : Spine Q e f o) (gi : Grid Q e f o d i) (ni : ¬ Origin Q i)
    (prod : Times Q e f b d j) (a x : X) :
    Grid Q e i a b x ↔ Grid Q e f a j x := by
  constructor
  · rintro ⟨ra,rb,ax,k,w,ck,rw,bw,xw⟩
    obtain ⟨u,v,gw⟩ := p.cover w
    have bu := p.axis_unique rb gw.1 (link bw (flip gw.2.2.1))
    subst u
    have vj := p.incidence.rays.single (show Times Q e f b d v from
      ⟨w,k,gw,(px_corner p gi ni k).mp ck,rw⟩) prod
    subst v
    obtain ⟨l,t,cl,rt,jt,wt⟩ := gw.2.2.2
    exact ⟨ra,gw.2.1,ax,l,t,cl,rt,jt,link ((px_height p gi ni x w).mp xw) wt⟩
  intro g
  obtain ⟨w,k,gw,gk,rw⟩ := prod
  exact ⟨g.1,gw.1,g.2.2.1,k,w,(px_corner p gi ni k).mpr gk,rw,gw.2.2.1,
    (px_height p gi ni x w).mpr (p.incidence.height g gw)⟩

theorem px_panel_scale (p : Spine (Links K) e f o) (gi : Grid (Links K) e f o d i)
    (ni : ¬ Origin (Links K) i) (prod : Times (Links K) e f b d j) (a c : X) :
    JointPanel K e i o a b c e ↔ JointPanel K e f o a j c d := by
  have low := px_grid p gi ni (p.times_zero_left gi.2.1)
  have hi := px_grid p gi ni (p.unit_left gi.2.1)
  exact exists_congr fun x => exists_congr fun y => exists_congr fun u => exists_congr fun v =>
    and_congr (low a x) (and_congr (px_grid p gi ni prod o y)
      (and_congr (low c u) (and_congr (hi o v) Iff.rfl)))

#print axioms px_height
#print axioms px_corner
#print axioms px_grid
#print axioms px_panel_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
