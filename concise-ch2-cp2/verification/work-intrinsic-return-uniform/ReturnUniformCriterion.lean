import ReturnUniformNormalize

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


/-- A condition on incidence alone. The trial displacement can freeze. -/
def uf_datum (Q : X → X → Prop) :=
  (∃ e o M, gr_base Q e o M) ∧ ∀ x, ¬ Q x x

theorem uf_return : uf_datum Q ↔ ∃ e o M, gr_return Q e o M := by
  constructor
  · rintro ⟨⟨_,_,_,g⟩,clean⟩
    exact (uf_iff g).mpr clean
  rintro ⟨e,o,M,h⟩
  exact ⟨⟨e,o,M,h.1⟩,uf_clean h⟩

theorem uf_binary : uf_datum Q ↔
    ∃ e, Equivalent Q (Links (dc_rebuild Q e)) ∧ ir_table (dc_rebuild Q e) :=
  uf_return.trans gr_unmarked

theorem uf_relation : uf_datum Q ↔
    ∃ K : X → X → X → Prop, Equivalent Q (Links K) ∧ ir_table K := by
  apply Iff.trans _ ir_relation
  exact uf_return.trans (exists_congr fun _ => exists_congr fun _ =>
    (exists_congr fun _ => gr_exact).trans ex_marked)

/-- Given a trial with no loops, recalibrate on its own axis. The same
    point serves as unit at all finite recording depths. -/
theorem uf_solution (g : gr_base Q e o M) (clean : ∀ x, ¬ Q x x) :
    ∃ a N, Radial Q e a ∧ gr_return Q a o N ∧
      let K := Dual Q a true
      Equivalent Q (Links K) ∧ ir_table K ∧ Agree (Seed.Rebuild K) K ∧
      (∀ x y, AxisValue Q a (K x y)) ∧
      (∀ x n, ∃ y, gr_past Q N x (n+1) y ∧ ¬ gr_past Q N x n y) ∧
      ∀ n, fold_record K n (uf_datum Q ∧ gr_return Q a o N ∧
        (∀ (Y : Type) (R : Y → Y → Prop), uf_datum R ↔
          ∃ L : Y → Y → Y → Prop, Equivalent R (Links L) ∧ ir_table L) ∧
        (∀ j P, fold_record K j P ↔ P)) := by
  obtain ⟨a,U,V,ra,_,_,h⟩ := (uf_dichotomy g).resolve_left fun ⟨x,_,xx⟩ => clean x xx
  obtain ⟨b,c⟩ := ex_reconstruct (gr_exact.mp h)
  have r := ir_reproduce b c
  refine ⟨a,_,ra,h,(ir_read b c).1,r,ir_fixed b c,(ir_read b c).2,?_,
    fun n => (ir_fold r n _).mpr ⟨⟨⟨_,_,_,g⟩,clean⟩,h,fun _ _ => uf_relation,ir_fold r⟩⟩
  intro x i
  obtain ⟨_,_,y,_,t,s,_⟩ := gr_grows h x i
  exact ⟨y,t,s⟩

#print axioms uf_datum
#print axioms uf_return
#print axioms uf_binary
#print axioms uf_relation
#print axioms uf_solution
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
