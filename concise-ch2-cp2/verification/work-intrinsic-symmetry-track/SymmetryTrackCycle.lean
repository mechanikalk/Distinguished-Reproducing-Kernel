import SymmetryTrackSite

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

/-- Transport silence along an incidence correspondence. Only
    one preimage, supplied by the ray lemma, is needed at a time. -/
theorem sn_move_quiet (g : Bridge Q Q D) (xu : D x u) (yv : D y v)
    (h : sx_quiet Q x y) : sx_quiet Q u v := by
  intro t rt hit
  obtain ⟨a,at',_,ra⟩ := g.flip.ray xu rt
  exact h a ra ((g.edge yv at').mpr hit)

/-- Put x on the first axis. Silence places y on the transverse
    axis. Exchanging the axes makes the ordinary reach test apply
    with y as the reference direction. -/
theorem sn_resolve (s : Start Q e f o) (x y z : X)
    (nx : ¬ Origin Q x) (ny : ¬ Origin Q y) (xy : sx_quiet Q x y) :
    (∃ t, Radial Q y t ∧ Q z t) ∨ Aligned Q x z := by
  have p := (start_iff.mp s).realizes.spine
  obtain ⟨D,a,g,xa,ra,_⟩ := p.orbits x
  obtain ⟨b,yb⟩ := g.left y
  obtain ⟨c,zc⟩ := g.left z
  have na : ¬ Origin Q a := fun h => nx ((g.origin xa).mpr h)
  have fb := sx_residual p (x:=b) (fun t rt =>
    sn_move_quiet g xa yb xy t ((p.pencil ra na t).mpr rt))
  obtain ⟨E,m,ef,fe,_⟩ := p.exchange
  obtain ⟨u,bu⟩ := m.left b
  obtain ⟨v,cv⟩ := m.left c
  have ru := (p.aligned_axis u).mp (four_aligned m fe bu fb)
  have nu : ¬ Origin Q u := fun h => ny ((g.origin yb).mpr ((m.origin bu).mpr h))
  rcases sx_reach_of s v with ⟨t,rt,vt⟩|fv
  · obtain ⟨j,jt,_,rj⟩ := m.flip.ray bu ((p.pencil ru nu t).mpr rt)
    obtain ⟨k,kj,_,rk⟩ := g.flip.ray yb rj
    exact .inl ⟨k,rk,(g.edge zc kj).mpr ((m.edge cv jt).mpr vt)⟩
  have rc := (p.aligned_axis c).mp (four_aligned m.flip ef cv fv)
  exact .inr (four_aligned g.flip xa zc ⟨c,(p.pencil ra na c).mpr rc,fun _ => Iff.rfl⟩)

/-- Taking a live silent direction twice recovers exactly the
    original pencil, including the silent origin. -/
theorem sn_cycle (s : Start Q e f o) (x z : X) (nx : ¬ Origin Q x) :
    (∃ y, ¬ Origin Q y ∧ sx_quiet Q x y ∧ sx_quiet Q y z) ↔ Aligned Q x z := by
  constructor
  · rintro ⟨y,ny,xy,yz⟩
    exact (sn_resolve s x y z nx ny xy).resolve_left
      (fun ⟨t,rt,zt⟩ => yz t rt zt)
  intro xz
  have p := (start_iff.mp s).realizes.spine
  obtain ⟨D,a,g,xa,ra,_⟩ := p.orbits x
  obtain ⟨y,yf⟩ := g.right f
  obtain ⟨b,zb⟩ := g.left z
  have na : ¬ Origin Q a := fun h => nx ((g.origin xa).mpr h)
  obtain ⟨t,rt,row⟩ := four_aligned g xa zb xz
  have rb := (p.aligned_axis b).mp ⟨t,(p.pencil ra na t).mp rt,row⟩
  refine ⟨y,fun h => p.upright ((g.origin yf).mp h),?_,?_⟩
  · apply sn_move_quiet g.flip xa yf
    exact fun t rt h => p.origin t ((p.high t ((p.pencil ra na t).mp rt)).mpr h)
  apply sn_move_quiet g.flip yf zb
  exact fun t rt h => p.origin t (((p.low b).mp rb t rt).mpr h)

#print axioms sn_move_quiet
#print axioms sn_resolve
#print axioms sn_cycle
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

