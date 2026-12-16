import ClosureHeight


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

/-- At a single anchor y, read an incoming and an outgoing cell.
    If a linked probe succeeds on any such path, it succeeds also
    on a path ending where it started. -/
def cl_loop (K : X → X → X → Prop) (y : X) :=
  ∀ M N, LinkedPair K M N →
    (∃ a b u v, K a y u ∧ K y b v ∧ ProbeHit (Links K) M u v) →
      ∃ x s t, K x y s ∧ K y x t ∧ ProbeHit (Links K) M s t

theorem cl_close (r : ReturnsAt K e f o) (full : cl_full K)
    (ny : ¬ Origin (Links K) y) (l : K a b u) (m : K c d v)
    {S : X → Prop} (fs : Batch S) :
    ∃ x s t, K x y s ∧ K y x t ∧ SameProbes (Links K) u v s t ∧
      ∀ w, S w → ¬ SameRow (Links K) x w := by
  obtain ⟨k,s,t,ke,ek,same⟩ := cl_all r (cl_history r full) l m
  obtain ⟨x,xy,yx,fresh⟩ := cl_at r ny ke ek fs
  exact ⟨x,s,t,xy,yx,same,fresh⟩

theorem cl_every (r : ReturnsAt K e f o) (full : cl_full K)
    (ny : ¬ Origin (Links K) y) : cl_loop K y := by
  rintro M N pair ⟨a,b,u,v,l,m,old⟩
  obtain ⟨x,s,t,xy,yx,same,_⟩ := cl_close r full ny l m (Release.single y)
  exact ⟨x,s,t,xy,yx,pair.probe_dilate.mpr ((same _ pair.dilate).mp (pair.probe_dilate.mp old))⟩

theorem cl_linked (r : ReturnsAt K e f o) (dil : Dilation (Links K) D)
    (old : ProbeHit (Links K) D x y) :
    ∃ M N, LinkedPair K M N ∧ ∀ a b, ProbeHit (Links K) M a b ↔ ProbeHit (Links K) D a b := by
  have p := r.spine
  obtain ⟨q,eq⟩ := dil.total e
  obtain ⟨_,_,pair,_⟩ := pair_value p x y
  have nq : ¬ Origin (Links K) q := fun z => z _ (links_swap ((probe_at pair dil eq).mp old))
  have rq := dil.ray eq
  have al := (p.aligned_axis q).mpr rq
  obtain ⟨M,N,m,mq⟩ := (r.1.2.2.1.1 q al).resolve_left (fun bad => nq (bad.symm ▸ p.origin))
  refine ⟨M,N,m,?_⟩
  intro a b
  obtain ⟨_,_,ab,_⟩ := pair_value p a b
  exact m.probe_dilate.trans ((probe_at ab m.dilate ⟨rq,q,mq,fun _ => Iff.rfl⟩).trans
    (probe_at ab dil eq).symm)

/-- At any one live anchor, the local path test suffices for all
    dilations and arbitrary pairs of cells on the whole table. -/
theorem cl_loop_iff (r : ReturnsAt K e f o) (ny : ¬ Origin (Links K) y) :
    cl_loop K y ↔ cl_full K := by
  refine ⟨?_,fun full => cl_every r full ny⟩
  rintro loop D dil ⟨a,b,c,d,u,v,l,m,old⟩
  obtain ⟨M,N,pair,same⟩ := cl_linked r dil old
  obtain ⟨_,ba⟩ := Escape.table_value r b a
  obtain ⟨_,dc⟩ := Escape.table_value r d c
  obtain ⟨i,iy,_⟩ := cl_at r ny l ba (Release.single y)
  obtain ⟨j,_,yj,_⟩ := cl_at r ny dc m (Release.single y)
  obtain ⟨x,s,t,xy,yx,hit⟩ := loop M N pair ⟨i,j,u,v,iy,yj,(same u v).mpr old⟩
  exact ⟨x,y,s,t,xy,yx,(same s t).mp hit⟩

#print axioms cl_loop
#print axioms cl_close
#print axioms cl_every
#print axioms cl_linked
#print axioms cl_loop_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
