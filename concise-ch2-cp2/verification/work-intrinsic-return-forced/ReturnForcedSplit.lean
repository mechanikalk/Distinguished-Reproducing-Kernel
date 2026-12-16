import ReturnForcedNormal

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

/-- Turn a perpendicular of the first point onto the reference axis.
    The second point is then quiet on that axis or admits a common
    contact with the first. The two original names can have aliases. -/
theorem fj_split (g : fj_base Q e o M) (ny : ¬ Origin Q y) (nz : ¬ Origin Q z) :
    Aligned Q y z ∨ ∃ p, Q p y ∧ Q p z := by
  have zero := (fj_origin g).1
  have live := ex_live_e g.1 g.2.1
  have s := sx_graph g.1 zero live
  have ho := (s.origin o).mp zero
  have ne : ¬ Origin (Links (sx_edges Q e o)) e := fun x => live ((s.origin e).mpr x)
  have ax := gr_axes g.1 zero live (fj_local_axis g)
  have rot := gr_orient s g.2.2.2.1
  obtain ⟨f,nf,ef⟩ := fj_quiet g
  obtain ⟨k,nk,ky⟩ := tr_perp ho ne ax rot (fun x => nf ((s.origin f).mpr x)) ((sc_transfer s).mp ef) y
  obtain ⟨b,D,d,kb,eb⟩ := g.2.2.2.1 k
  obtain ⟨u,yu⟩ := d.left y
  obtain ⟨v,zv⟩ := d.left z
  have nu : ¬ Origin Q u := fun x => ny ((d.origin yu).mpr x)
  have nv : ¬ Origin Q v := fun x => nz ((d.origin zv).mpr x)
  have nb : ¬ Origin Q b := fun x => nk ((s.origin k).mp ((d.origin kb).mpr x))
  have bu := sn_move_quiet d kb yu ((sc_transfer s).mpr ky)
  have proj : Same Q b o u :=
    fun t rt => ⟨fun h => (zero t h).elim,fun h => (bu t rt h).elim⟩
  have eu : sx_quiet Q e u :=
    fun t rt h => zero t (((fj_four_change g live nb eb o u).mp proj t rt).mpr h)
  have nu' : ¬ Origin (Links (sx_edges Q e o)) u := fun x => nu ((s.origin u).mpr x)
  have nv' : ¬ Origin (Links (sx_edges Q e o)) v := fun x => nv ((s.origin v).mpr x)
  have r := (fj_local_axis g).1
  have test (a : X) : (∃ t, Radial (Links (sx_edges Q e o)) e t ∧
      Links (sx_edges Q e o) a t) ∨ sx_quiet (Links (sx_edges Q e o)) e a :=
    (ex_decide g.1 g.2.1 r a).imp (fun ⟨t,rt,h⟩ =>
      ⟨t,(s.radial _ _).mp rt,(s _ _).mp h⟩) (sc_transfer s).mp
  rcases test v with hit|quiet
  · obtain ⟨a,ua⟩ := ((fj_classify g u).2).resolve_left (fun eq => nu (eq.symm ▸ zero))
    obtain ⟨b,vb⟩ := ((fj_classify g v).2).resolve_left (fun eq => nv (eq.symm ▸ zero))
    obtain ⟨w,wu,proj'⟩ := tr_meet ho ne ax rot (parallel_under s g.2.1.1) g.2.1.2.1
      nu' ((sc_transfer s).mp eu) test nv' hit ((s _ _).mp (g.1 _ _ ua)) b
    obtain ⟨p,pw⟩ := d.right w
    have wv := (proj' v (.inl rfl)).mp ((s _ _).mp (g.1 _ _ vb))
    exact .inr ⟨p,(d.edge pw yu).mpr ((s _ _).mpr wu),(d.edge pw zv).mpr ((s _ _).mpr wv)⟩
  have uv := tr_local ho ne ax rot (tr_layers s r) (fun q => fj_not_quiet g ((sc_transfer s).mpr q))
    nu' ne ((sc_transfer s).mp (fj_reverse g nu eu)) quiet
  exact .inl ((ir_aligned d yu zv).mpr ((aligned_change s _ _).mpr uv))

#print axioms fj_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
