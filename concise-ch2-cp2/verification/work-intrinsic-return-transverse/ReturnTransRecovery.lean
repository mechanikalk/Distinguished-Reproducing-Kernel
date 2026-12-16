import ReturnTransEarly
import ReturnTransOrder
import ReturnTransJoint
import ReturnKeepCore
import ReturnKeepCompare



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


/-- On the same binary geometry the crossed comparisons hold precisely
    when the sparse seed admits a retained answer with a consistent
    unit at the origin. No cubing formula occurs in the test. -/
theorem tr_meter (g : tr_plane Q e o M) :
    (∀ D T, sc_pair Q D T → ge_cross Q e D T) ↔
    ∃ L, kp_answer Q e o L ∧ ∀ z, ReadS L o o z → z=e := by
  refine Iff.trans ?_ kp_meter_iff
  constructor
  · intro h
    exact tr_chart_iff.mp ⟨M,tr_order_iff.mpr ⟨g,h⟩⟩
  intro b D T m
  obtain ⟨_,st⟩ := dg_start.mp b
  obtain ⟨_,_,ae⟩ := tr_calibrate (tr_zero g) g.2.2.2.1
  exact tr_cross_of st ae m

/-- For a fixed incidence, origin and unit, there exists a productive
    reply and every productive reply selects the same two signs. -/
theorem tr_selection (g : tr_plane Q e o M)
    (cross : ∀ D T, sc_pair Q D T → ge_cross Q e D T) :
    (∃ K, FullReply (kp_seed Q e o) K) ∧
    ∀ K, FullReply (kp_seed Q e o) K → WholeComparison K ∧
      Agree K (Dual Q e true) ∧ Agree (sh_table K) (Dual Q e false) ∧
      (∀ a, dg_uniform K a ↔ a=e) := by
  have b := tr_chart_iff.mp ⟨M,tr_order_iff.mpr ⟨g,cross⟩⟩
  obtain ⟨K,a,_⟩ := (tr_meter g).mp cross
  refine ⟨⟨K,a.1⟩,?_⟩
  intro L r
  obtain ⟨_,w,u,v⟩ := kp_every_accepted b r
  exact ⟨w,kp_every b r,v,u⟩

/-- The marked table records the geometry, the displacement, the
    projective readings, the exponent test and its finite recording rule. -/
theorem tr_record (h : tr_chart Q e o M) :
    let K := Dual Q e true
    ∃ f, ∀ n : Nat, fold_record K n
      (tr_plane Q e o M ∧ (∀ D T, sc_pair Q D T → ge_cross Q e D T) ∧
       Start Q e f o ∧ (∀ x y, Radial Q e x → (M x y ↔ Plus Q e f e x y)) ∧
       ReturnsAt K e f o ∧ WholeComparison K ∧ Equivalent Q (Links K) ∧
       Agree (sh_table K) (Dual Q e false) ∧ Partners K (sh_table K) e f o ∧
       (∀ a, dg_uniform K a ↔ a=e) ∧ IntrinsicChart K e f o ∧ PointLogic K ∧
       Agree (ReadQ K) (Projective.quadrance Q e true) ∧
       Agree (ReadS K) (Projective.spread Q e true) ∧
       ∃ t d, Plus (Links K) e f e e t ∧ K e e d ∧
         ∀ k : Nat, Power (Links K) e f t k d ↔ k=3) ∧
      fold_record K n (∀ k : Nat, ∀ P : Prop, fold_record K k P ↔ P) := by
  obtain ⟨g,c⟩ := tr_order_iff.mp h
  obtain ⟨f,st⟩ := tr_start h
  obtain ⟨r,v,q,s⟩ := sx_dual st
  refine ⟨f,?_⟩
  intro n
  obtain ⟨_,_,_,_,_,_,rules⟩ := fr_record r n
  exact ⟨fold_write r n _ ⟨g,c,st,
    fun _ y rx => tr_early_increment g (sx_table st).spine rx y,
    r,datum_full r.datum,v,fun x y z => (sh_exact r x y z).trans (v.dual e false x y z).symm,
    sh_partner r,dg_uniform_iff r,r.source.intrinsic_chart,r.source.point_logic,q,s,
    (sx_scale st).2.2⟩,rules⟩

theorem tr_unmarked : (∃ e o M, tr_joint Q e o M) ↔
    ∃ e, Equivalent Q (Links (dc_rebuild Q e)) ∧ ir_table (dc_rebuild Q e) :=
  tr_binary.trans dc_binary

theorem tr_joint_record (h : tr_joint Q e o M) (n : Nat) :
    let K := Dual Q e true
    fold_record K n (tr_joint Q e o M ∧ Origin Q o ∧ sx_step Q e o ∧ ge_shift Q e o ∧
      (∀ k, ¬ Origin Q k → sx_quiet Q e k → Slide Q k M) ∧ Equivalent Q (Links K) ∧
      ir_table K ∧ (∀ j : Nat, ∀ P : Prop, fold_record K j P ↔ P)) := by
  obtain ⟨g,c⟩ := tr_recover h
  obtain ⟨z,t,s,all⟩ := tr_restore h
  have r := ir_reproduce g c
  exact (ir_fold r n _).mpr ⟨h,z,t,s,all,(ir_read g c).1,r,ir_fold r⟩

#print axioms tr_meter
#print axioms tr_selection
#print axioms tr_record
#print axioms tr_unmarked
#print axioms tr_joint_record
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
