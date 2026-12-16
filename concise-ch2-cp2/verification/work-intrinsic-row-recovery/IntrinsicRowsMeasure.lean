import IntrinsicRowsMark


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

theorem ir_measure_direct (g : ir_base Q e o) (c : sc_cycle Q e o)
    (sign : Bool) (x y q t : X) :
    Measure Q e sign x y q t ↔ Projective.metric Q e sign x y q t := by
  obtain ⟨p,Y,R,G,E,F,O,d,sep,de,_,st,_⟩ := ir_iff.mp ⟨g,c⟩
  have s : DistinctAxis R E := fun _ h => sep _ _ h
  obtain ⟨u,dx⟩ := d.left x
  obtain ⟨v,dy⟩ := d.left y
  obtain ⟨w,dq⟩ := d.left q
  obtain ⟨l,dt⟩ := d.left t
  have r := sx_table st
  apply Iff.trans _ ((measure_direct r.spine r.anchor sign u v w l).trans
    (ir_carry_metric p s d de sign dx dy dq dt).symm)
  refine ir_carry_exists d fun du => ir_carry_exists d fun dv =>
    ir_carry_exists d fun dd => ir_carry_exists d fun da =>
    ir_carry_exists d fun db => ir_carry_exists d fun dc => ?_
  exact and_congr (ir_carry_form p s d de sign dx dx du)
    (and_congr (ir_carry_form p s d de sign dy dy dv)
    (and_congr (ir_carry_times p s d de du dv dd)
    (and_congr (not_congr (d.origin dd))
    (and_congr (ir_carry_form p s d de sign dx dy da)
    (and_congr (ir_carry_form p s d de sign dy dx db)
    (and_congr (ir_carry_times p s d de da db dc)
    (and_congr (ir_carry_times p s d de dt dd dc) (ir_carry_plus p s d de dt dq de))))))))

/-- Read both invariants from the compact table without supplying the unit. -/
theorem ir_readings (g : ir_base Q e o) (c : sc_cycle Q e o) :
    let A := Dual Q e true
    Agree (ReadQ A) (Projective.quadrance Q e true) ∧
    Agree (ReadS A) (Projective.spread Q e true) := by
  have eq := (ir_mark g c).2.2.2.2
  have read (x y q t : X) : Measure (TableEdges (Dual Q e true)) e true x y q t ↔
      Projective.metric Q e true x y q t :=
    (measure_under eq true).trans (ir_measure_direct g c true x y q t)
  exact ⟨fun x y q => (ir_at_unit g c (fun j =>
      Distance (TableEdges (Dual Q e true)) j true x y q)).trans
      (exists_congr fun t => read x y q t),
    fun x y t => (ir_at_unit g c (fun j =>
      Angle (TableEdges (Dual Q e true)) j true x y t)).trans
      (exists_congr fun q => read x y q t)⟩

theorem ir_fixed (g : ir_base Q e o) (c : sc_cycle Q e o) :
    Agree (Seed.Rebuild (Dual Q e true)) (Dual Q e true) := by
  obtain ⟨_,row,unit,no,eq⟩ := ir_mark g c
  intro x y z
  constructor
  · rintro ⟨u,v,r,h|h⟩
    · exact (no h.1).elim
    obtain rfl := unit u v r
    exact (eq.dual _ true x y z).mp h.2
  exact fun h => ⟨o,e,row,.inr ⟨no,(eq.dual e true x y z).mpr h⟩⟩

#print axioms ir_measure_direct
#print axioms ir_readings
#print axioms ir_fixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
