import ReturnUniformSelection
import ReturnShiftModels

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


variable {L A B : X → X → X → Prop}

/-- Diagonal spread identifies the unit on the original names, for
    every reply, even with repeated names away from the axis. -/
theorem uf_meter (h : gr_return Q e o M) (r : uf_reply Q e o K L) (x z : X) :
    ReadS K x x z ↔ z=e := by
  have eq := ((uf_test h).mp r).1
  obtain ⟨_,m⟩ := sh_metric_along eq (fun _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl)
  obtain ⟨b,c⟩ := ex_reconstruct (gr_exact.mp h)
  obtain ⟨p,Y,R,G,E,F,O,d,sep,de,_,st,_⟩ := ir_iff.mp ⟨b,c⟩
  have s : DistinctAxis R E := fun _ row => sep _ _ row
  obtain ⟨u,dx⟩ := d.left x
  obtain ⟨w,dz⟩ := d.left z
  obtain ⟨j,_,_,spread⟩ := sx_dual st
  exact (m x x z).trans (((ir_readings b c).2 x x z).trans
    ((ir_carry_spread p s d de true dx dx dz).trans
    ((spread u u w).symm.trans (((dg_read j).1 u w).trans (ir_carry_unit p s d de dz).symm))))

/-- Once the evaluation law holds, one shared diagonal reading is
    necessary and sufficient for equality of both entire tables. -/
theorem uf_common (h : gr_return Q e o M) (j : gr_return Q a b N)
    (r : uf_reply Q e o K L) (s : uf_reply Q a b A B) (x y : X) :
    (∃ z, ReadS K x x z ∧ ReadS A y y z) ↔ Agree K A ∧ Agree L B := by
  obtain ⟨one,two⟩ := uf_equal h j r s
  constructor
  · rintro ⟨z,k,t⟩
    have eq := ((uf_meter j s y z).mp t).symm.trans ((uf_meter h r x z).mp k)
    exact ⟨one.mpr eq,two eq⟩
  exact fun g => ⟨e,(uf_meter h r x e).mpr rfl,(uf_meter j s y e).mpr (one.mp g.1).symm⟩

theorem uf_thin (h : gr_return Q e o M) (r : uf_reply Q e o K L) (thin : Thin Q) :
    WholeComparison K := by
  obtain ⟨b,c⟩ := ex_reconstruct (gr_exact.mp h)
  obtain ⟨f,st,_⟩ := sc_recover.mp ⟨ir_relax.mpr ⟨thin,b⟩,c⟩
  have eq := ((uf_test h).mp r).1
  exact (datum_full (sx_dual st).1.datum).congr (fun x y z => (eq x y z).symm)

/-- On one admissible geometry a two-cycle keeps all measurements
    and the same unit but can never be a reply, even after changing
    the marks, displacement and row presentation. -/
theorem uf_metric_closed :
    ∃ (X : Type) (K : X → X → X → Prop) (e : X) (F : Nat → X → X → X → Prop),
      uf_datum (Links K) ∧ WholeComparison K ∧
      (∃ t, K e e t ∧ ¬ F 0 e e t ∧ F 0 e e e ∧ ¬ K e e e) ∧
      ∀ n : Nat, Agree (F n.succ) (sh_table (F n)) ∧
        Agree (F n.succ.succ) (F n) ∧ ¬ Agree (F n.succ) (F n) ∧
        Agree (ReadQ (F n)) (ReadQ K) ∧ Agree (ReadS (F n)) (ReadS K) ∧
        (∀ x z, ReadS (F n) x x z ↔ z=e) ∧
        ¬ ∃ a b M L, gr_return (Links K) a b M ∧ uf_reply (Links K) a b (F n) L := by
  obtain ⟨X,K,e,f,o,F,r,base,t,steps⟩ := sh_evaluation
  refine ⟨X,K,e,F,uf_relation.mpr (ir_relation.mp base),datum_full r.datum,t,?_⟩
  intro n
  obtain ⟨s,j,k,q,m,u,fail⟩ := steps n
  refine ⟨s,j,k,q,m,u,?_⟩
  rintro ⟨_,_,_,_,h,g⟩
  exact fail (uf_thin h g r.thin)

#print axioms uf_meter
#print axioms uf_common
#print axioms uf_thin
#print axioms uf_metric_closed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
