import ReturnGrowExample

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


variable {P R U V A B T : X → X → Prop}

/-- Every point can be reached by a motion of the same projection
    geometry. No requirement of progress is used. -/
theorem uf_move (g : gr_base Q e o M) (x : X) : ∃ T, Generation.Parallel Q T ∧ T o x := by
  have z := (gr_origin g).1
  have l := ex_live_e g.1 g.2.1
  have s := sx_graph g.1 z l
  obtain ⟨_,p,u⟩ := rl_translate ((s.origin o).mp z) (fun h => l ((s.origin e).mpr h))
    (gr_axes g.1 z l (gr_local g)) (gr_orient s g.2.2.2.1)
    (parallel_under s g.2.1.1) g.2.1.2.1 x
  exact ⟨_,parallel_under s.reverse p,u⟩

theorem uf_pair (g : gr_base Q e o M) (d : sc_pair Q U V) :
    Generation.Parallel Q U ∧ U o o := by
  obtain ⟨z,c,_⟩ := gr_origin g
  have s := sx_graph g.1 z (ex_live_e g.1 g.2.1)
  obtain ⟨a,oa⟩ := d.1.1 o
  exact ⟨parallel_under s.reverse (sc_link g.1 s d).parallel,
    (c a).mp ((sc_origin d oa).mp z) ▸ oa⟩

theorem uf_live (g : gr_base Q e o M) (p : Generation.Parallel Q P)
    (oo : P o o) (xy : P x y) : Origin Q x ↔ Origin Q y := by
  obtain ⟨z,c,_⟩ := gr_origin g
  constructor
  · intro zx
    have row := dc_parallel_row g.1 p oo xy (fun t => ⟨fun h => (z t h).elim,fun h => (zx t h).elim⟩)
    exact fun t h => z t ((row t).mpr h)
  intro zy
  have row := dc_parallel_row g.1 (parallel_reverse p) oo xy
    (fun t => ⟨fun h => (z t h).elim,fun h => (zy t h).elim⟩)
  exact fun t h => z t ((row t).mpr h)

/-- Every parallel motion fixing zero preserves each direction. -/
theorem uf_aligned (g : gr_base Q e o M) (p : Generation.Parallel Q P)
    (oo : P o o) (xy : P x y) : Aligned Q x y := by
  obtain ⟨z,c,_⟩ := gr_origin g
  have r := gr_local g
  have l := ex_live_e g.1 g.2.1
  have s := sx_graph g.1 z l
  have ax := gr_axes g.1 z l r
  have rot := gr_orient s g.2.2.2.1
  have ho := (s.origin o).mp z
  have ne := fun h => l ((s.origin e).mpr h)
  obtain ⟨f,_,_,nf,ef,_⟩ := g.2.2.2.2
  obtain ⟨k,nk,kx⟩ := tr_perp ho ne ax rot (fun h => nf ((s.origin f).mpr h))
    ((sc_transfer s).mp ef) x
  have self : ¬ sx_quiet Q e e := fun q => z e (((ex_contact g.1 g.2.1 r.1).2 _ _ g.2.1.2.1).mpr q)
  have quiet : Same (Links (sx_edges Q e o)) k o x :=
    fun t rt => ⟨fun h => (ho t h).elim,fun h => (kx t rt h).elim⟩
  have ky := ((parallel_under s p).compare nk oo xy).mp quiet
  rcases (ex_classify g.1 g.2.1 r.1 (fun _ h => ct_partner r h) g.2.2.2.1 x).2 with eq|⟨t,xt⟩
  · have zy := (uf_live g p oo xy).mp ((c x).mpr eq)
    exact ⟨y,zero_axis zy,fun _ => Iff.rfl⟩
  have nx := fun h => (s.origin x).mpr h t xt
  exact (aligned_change s _ _).mpr (tr_local ho ne ax rot (tr_layers s r.1)
    (fun q => self ((sc_transfer s).mpr q)) nx nk (sc_reverse ho ax rot nx kx)
    (fun t rt h => ho t ((ky t rt).mpr h)))

#print axioms uf_move
#print axioms uf_pair
#print axioms uf_live
#print axioms uf_aligned
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
