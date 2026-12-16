import DualChartAxis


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

/-- Compute a compact entry using the radial change of variables
    and only negative-form comparison labels inside the ball. -/
def dc_rebuild (Q : X → X → Prop) (e x y z : X) :=
  ∃ u v a b j k l, dc_map Q e x u ∧ dc_map Q e y v ∧ dc_five Q e u v a b j k l ∧
    dc_decode Q e a b j k l z

theorem dc_recovery (chart : dc_chart K e) : Agree K (dc_rebuild (Links K) e) := by
  obtain ⟨all,im,_,_,five,test⟩ := chart
  intro x y z
  constructor
  · intro h
    obtain ⟨u,s⟩ := all x
    obtain ⟨v,t⟩ := all y
    obtain ⟨a,b,j,k,l,data⟩ := five u v ((im u).mpr ⟨x,s⟩) ((im v).mpr ⟨y,t⟩)
    exact ⟨u,v,a,b,j,k,l,s,t,data,(test _ _ _ _ s t _ _ _ _ _ data z).mp h⟩
  rintro ⟨_,_,_,_,_,_,_,s,t,data,res⟩
  exact (test _ _ _ _ s t _ _ _ _ _ data z).mpr res

variable {Y : Type} {R : Y → Y → Prop} {G : X → Y → Prop}
variable {E F O A B C J L P U V W : Y}

theorem dc_rebuild_map (p : DistinctAxis Q e) (s : DistinctAxis R E) (d : Bridge Q R G)
    (de : G e E) (sym : ∀ x y, Q x y → Q y x)
    (dx : G x A) (dy : G y B) (dz : G z C) :
    dc_rebuild Q e x y z ↔ dc_rebuild R E A B C := by
  refine ir_carry_exists d fun du => ir_carry_exists d fun dv => ir_carry_exists d fun da =>
    ir_carry_exists d fun db => ir_carry_exists d fun dj => ir_carry_exists d fun dk =>
    ir_carry_exists d fun dl => ?_
  refine and_congr (dc_map_bridge p s d de dx du) (and_congr (dc_map_bridge p s d de dy dv) ?_)
  exact and_congr (dc_five_map p s d de sym du dv da db dj dk dl)
    (dc_decode_map p s d de da db dj dk dl dz)

theorem dc_outcome (g : ir_base Q e o) (c : sc_cycle Q e o) :
    let A := Dual Q e true
    ir_table A ∧ Equivalent Q (Links A) ∧ dc_chart A e ∧ dc_two Q e o ∧
      Agree A (dc_rebuild Q e) := by
  have h := ir_reproduce g c
  have eq := (ir_read g c).1
  have p : DistinctAxis Q e := (ir_iff.mp ⟨g,c⟩).1
  have s : DistinctAxis (Links (Dual Q e true)) e := (ir_iff.mp (ir_change eq g c)).1
  have d : Bridge Q (Links (Dual Q e true)) Eq := by
    refine ⟨fun x => ⟨x,rfl⟩,fun x => ⟨x,rfl⟩,?_⟩
    rintro x y a b rfl rfl
    exact eq x y
  obtain ⟨a,b,row,zero,_,chart,i,j,obs,ne,two⟩ := dc_axis h
  have ea := (ir_mark g c).2.2.1 b a row
  subst a
  have ob := (d.origin (show b=b from rfl)).mpr zero
  have orig := g.2.1
  have bo := p (zero_axis orig) (y:=b)
    (fun t => ⟨fun bt => (ob t bt).elim,fun ot => (orig t ot).elim⟩)
  subst b
  have ph (x y : X) := dc_phase_map p s d rfl (Eq.refl o) g.1 (Eq.refl x) (Eq.refl y)
  refine ⟨h,eq,chart,⟨i,j,(ph _ _).mpr obs,ne,fun x =>
    (exists_congr fun y => ph x y).trans (two x)⟩,?_⟩
  intro x y z
  exact (dc_recovery chart x y z).trans
    (dc_rebuild_map p s d rfl g.1 (Eq.refl x) (Eq.refl y) (Eq.refl z)).symm

theorem dc_exact (g : ir_base Q e o) (c : sc_cycle Q e o) :
    let B := dc_rebuild Q e
    Equivalent Q (Links B) ∧ ir_table B := by
  obtain ⟨_,eq,_,_,agree⟩ := dc_outcome g c
  have d : Bridge Q Q Eq := by
    refine ⟨fun x => ⟨x,rfl⟩,fun x => ⟨x,rfl⟩,?_⟩
    rintro x y a b rfl rfl
    exact Iff.rfl
  have k : ir_carry Eq (Dual Q e true) (dc_rebuild Q e) := by
    rintro x y z u v w rfl rfl rfl
    exact agree x y z
  have links : Equivalent Q (Links (dc_rebuild Q e)) := fun x y =>
    (eq x y).trans (ir_links_map d k (Eq.refl x) (Eq.refl y))
  obtain ⟨base,cycle⟩ := ir_change links g c
  exact ⟨links,e,o,base,cycle,fun x y z => (agree x y z).symm.trans (links.dual e true x y z)⟩

#print axioms dc_rebuild
#print axioms dc_recovery
#print axioms dc_rebuild_map
#print axioms dc_outcome
#print axioms dc_exact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
