import ReturnUniformRigid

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

/-- Suppose two parallel motions agree at zero and have a second
    common output. If its two preimages have a common contact, the
    motions agree everywhere. There is no pinning of names off axis. -/
theorem uf_rigid_contact (g : gr_base Q e o M) (p : Generation.Parallel Q P)
    (r : Generation.Parallel Q R) (oa : P o a) (oa' : R o a)
    (xb : P x b) (yb : R y b) (xt : Q x t) (yt : Q y t)
    (zu : P z u) (zv : R z v) : SameRow Q u v := by
  have j := parallel_join p r
  obtain ⟨i,xi,row⟩ := uf_aligned g j ⟨a,oa,oa'⟩ (x:=x) (y:=y) ⟨b,xb,yb⟩
  obtain rfl := xi.resolve_right (fun miss => miss ⟨t,xt,(row t).mpr yt⟩)
  obtain ⟨w,wu⟩ := r.onto u
  have zw := uf_centred g j ⟨a,oa,oa'⟩ (fun h => h t xt) (a:=x) (b:=y)
    ⟨b,xb,yb⟩ row (x:=z) (y:=w) ⟨u,zu,wu⟩
  exact dc_parallel_row g.1 r wu zv (fun k => (zw k).symm)

/-- A single contact at a preimage of zero identifies the observed
    displacement among all parallel maps taking zero to the reference. -/
theorem uf_rigid_predecessor (g : gr_base Q e o M) (p : Generation.Parallel Q P)
    (oe : P o e) (to' : P t o) (te : Q t e) (xu : M x u) (xv : P x v) :
    SameRow Q u v := by
  have m := g.2.1
  obtain ⟨s,so⟩ := m.1.onto o
  have se := (m.2.2 s o so).resolve_right (fun ⟨k,_,ok⟩ => (gr_origin g).1 k ok)
  exact uf_rigid_contact g m.1 p m.2.1 oe so to' se te xu xv

/-- One verified preimage suffices for the full contact alternative.
    This comparison requires an existing base on the same marks. -/
theorem uf_rigid_alternative (g : gr_base Q e o M) (p : Generation.Parallel Q P)
    (oe : P o e) : ex_shift Q e o P ↔ ∃ t, P t o ∧ Q t e := by
  constructor
  · intro s
    obtain ⟨t,ot⟩ := p.onto o
    exact ⟨t,ot,(s.2.2 _ _ ot).resolve_right fun ⟨k,_,ok⟩ => (gr_origin g).1 k ok⟩
  rintro ⟨t,ot,te⟩
  refine ⟨p,oe,?_⟩
  intro x y xy
  obtain ⟨z,xz⟩ := g.2.1.1.total x
  have both := uf_rigid_predecessor g p oe ot te xz xy
  exact (g.2.1.2.2 _ _ xz).imp id (fun ⟨k,r,h⟩ => ⟨k,r,(both k).mp h⟩)

/-- Even when growth fails, displacements on the same marks agree
    pointwise up to identical rows. -/
theorem uf_rigid_shift (g : gr_base Q e o M) (s : ex_shift Q e o N)
    (xu : M x u) (xv : N x v) : SameRow Q u v := by
  obtain ⟨_,ot,te⟩ := (uf_rigid_alternative g s.1 s.2.1).mp s
  exact uf_rigid_predecessor g s.1 s.2.1 ot te xu xv

#print axioms uf_rigid_contact
#print axioms uf_rigid_predecessor
#print axioms uf_rigid_alternative
#print axioms uf_rigid_shift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
