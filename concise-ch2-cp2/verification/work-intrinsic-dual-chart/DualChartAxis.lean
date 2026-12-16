import DualChartDirections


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

variable {Y : Type} {R : Y → Y → Prop} {G : X → Y → Prop}
variable {E F O A B C J L P U V W : Y}

theorem dc_double_map (p : DistinctAxis Q e) (s : DistinctAxis R E) (d : Bridge Q R G)
    (de : G e E) (sym : ∀ x y, Q x y → Q y x) (du : G u U) (dv : G v V) (di : G i A) :
    dc_double Q e u v i ↔ dc_double R E U V A := by
  refine ir_carry_exists d fun da => ir_carry_exists d fun db => ir_carry_exists d fun dc =>
    ir_carry_exists d fun dh => ir_carry_exists d fun dt => ?_
  refine and_congr (dc_probe_map p s d de sym du dv da db dc) ?_
  refine and_congr (dc_reading_map p s d de da db dc dh) ?_
  exact and_congr (ir_carry_plus p s d de de de dt) (ir_carry_times p s d de dt dh di)

theorem dc_phase_map (p : DistinctAxis Q e) (s : DistinctAxis R E) (d : Bridge Q R G)
    (de : G e E) (dz : G o O) (sym : ∀ x y, Q x y → Q y x) (di : G i A) (dj : G j B) :
    dc_phase Q e o i j ↔ dc_phase R E O A B := by
  refine ir_carry_exists d fun du => ir_carry_exists d fun dv => ?_
  refine and_congr (dc_interior_map d sym du) (and_congr (dc_interior_map d sym dv) ?_)
  refine and_congr (dc_double_map p s d de sym du dv di) ?_
  refine and_congr (dc_double_map p s d de sym dv du dj) ?_
  exact and_congr (ir_carry_times p s d de di dj de) (ir_carry_plus p s d de di dj dz)

def dc_two (Q : X → X → Prop) (e o : X) :=
  ∃ i j, dc_phase Q e o i j ∧ i≠j ∧ ∀ x, (∃ y, dc_phase Q e o x y) ↔ x=i ∨ x=j

theorem dc_axis (h : ir_table K) :
    ∃ e o, ConstantRow K o e ∧ Origin (Links K) o ∧ (∀ x z, ConstantRow K x z → z=e) ∧
      dc_chart K e ∧ dc_two (Links K) e o := by
  obtain ⟨e,o,Y,L,G,E,F,O,row,zero,only,d,de,dz,_,p,s,r,hist⟩ := rg_view h
  obtain ⟨e',o',row',_,chart⟩ := dc_return h
  obtain rfl := only o' e' row'
  obtain ⟨_,I,J,out⟩ := (dc_local r).mp hist
  obtain ⟨ne,two⟩ := dc_orientations r out
  obtain ⟨i,di⟩ := d.right I
  obtain ⟨j,dj⟩ := d.right J
  have adj := ((Cycle.output_iff r).mp (dc_output r out)).1
  have ri := (ir_carry_radial p s d de di).mpr adj.radial
  have rj := (ir_carry_radial p s d de dj).mpr adj.1
  have sym := dc_sym (K:=K)
  refine ⟨_,_,row,zero,only,chart,i,j,(dc_phase_map p s d de dz sym di dj).mpr out,?_,?_⟩
  · intro ij
    subst j
    exact (ne (s adj.1 ((ir_push_row d di dj).mp (fun _ => Iff.rfl))))
  intro x
  obtain ⟨A,dx⟩ := d.left x
  apply (ir_carry_exists d fun dy => dc_phase_map p s d de dz sym dx dy).trans
  apply (two A).trans
  apply or_congr
  · exact ⟨fun ai => p ri ((ir_push_row d dx di).mpr (ai ▸ (fun _ => Iff.rfl))),
      fun xi => s adj.radial ((ir_push_row d dx di).mp (xi ▸ (fun _ => Iff.rfl)))⟩
  exact ⟨fun aj => p rj ((ir_push_row d dx dj).mpr (aj ▸ (fun _ => Iff.rfl))),
    fun xj => s adj.1 ((ir_push_row d dx dj).mp (xj ▸ (fun _ => Iff.rfl)))⟩

#print axioms dc_double_map
#print axioms dc_phase_map
#print axioms dc_two
#print axioms dc_axis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
