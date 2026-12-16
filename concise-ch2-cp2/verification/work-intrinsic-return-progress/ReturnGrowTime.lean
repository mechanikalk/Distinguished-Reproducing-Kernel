import ReturnGrowCount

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


open NativeIncidencePlane (Numeral)
variable {n m : Nat}

/-- The scalar read from a transported point on the axis is unique.
    Its order is the index order used for the temperature test. -/
theorem gr_time (p : Spine Q e f o) (anc : Anchor Q e) (sep : ∀ x y, SameRow Q x y → x=y)
    (na : Numeral Q e f n a) (mb : Numeral Q e f m b)
    (xa : IntrinsicSum Q x a y) (xb : IntrinsicSum Q x b z)
    (s : Same Q e y z) : n=m := by
  have low {i : Nat} {c : X} (h : Numeral Q e f i c) : Same Q f o c := by
    obtain ⟨c',_,mk,only⟩ := index_value p i
    exact (p.low _).mp ((only c h).symm ▸ mk.radial)
  have same := (sum_laws p).reversible.back p.unit xa xb s
  have eq := sep _ _ (p.separate same (link (flip (low na)) (low mb)))
  exact Nat.le_antisymm
    (Nat.le_of_not_gt fun lt => ((index_order p anc mb na).mpr lt).2 eq.symm)
    (Nat.le_of_not_gt fun lt => ((index_order p anc na mb).mpr lt).2 eq)

/-- After any number of steps from any initial point, the single
    projection on e distinguishes exactly the elapsed indices. -/
theorem gr_clock (h : gr_return Q e o M)
    (p : gr_path M x n y) (q : gr_path M x m z) :
    (Same Q e y z ↔ n=m) ∧ (SameRow Q y z ↔ n=m) := by
  have r := gr_exact.mp h
  obtain ⟨_,Y,R,G,E,F,O,d,sep,de,_,st,_⟩ := ir_iff.mp (ex_reconstruct r)
  have chart := sx_table st
  have sp := chart.spine
  obtain ⟨u,dx⟩ := d.left x
  obtain ⟨v,dy⟩ := d.left y
  obtain ⟨w,dz⟩ := d.left z
  obtain ⟨a,na,ua⟩ := gr_count r d de sp sep p dx dy
  obtain ⟨b,mb,ub⟩ := gr_count r d de sp sep q dx dz
  have read : Same Q e y z → n=m := fun s =>
    gr_time sp chart.anchor sep na mb ua ub (d.same de dy dz s)
  have back : n=m → SameRow Q y z := by
    intro eq
    subst m
    obtain ⟨_,_,_,only⟩ := index_value sp n
    have ab := (only a na).trans (only b mb).symm
    subst b
    exact (ir_push_row d dy dz).mpr ((sum_laws sp).single ua ub)
  exact ⟨⟨read,fun eq t _ => back eq t⟩,⟨fun s => read (fun t _ => s t),back⟩⟩

theorem gr_no_loop (h : gr_return Q e o M) (r : gr_path M x (n+1) y) :
    ¬ Same Q e x y := fun s =>
  Nat.noConfusion ((gr_clock h (gr_start M x) r).1.mp s)

#print axioms gr_time
#print axioms gr_clock
#print axioms gr_no_loop
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
