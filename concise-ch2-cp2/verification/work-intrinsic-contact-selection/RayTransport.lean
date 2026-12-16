import RayNegative

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RayCycle
open Seed Direction Generation Continuity AreaLaw
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Radial Plus Times Grid Origin)
open MotionTest Fibres ContactsTest Readings Probes

variable {X : Type} {K : X → X → X → Prop} {e f o : X}


open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open PencilMoves (product_axis zero_axis)
variable {Q : X → X → Prop} {a b c d i j k t u v w x y z : X}
variable {D M N : X → X → Prop}

open NativeIncidencePlane (Same)
open Release
variable {r₁ r₂ q s : X}


theorem along_scale (p : Spine Q e f o) (nx : ¬ Origin Q x) (a : Aligned Q x y) :
    ∃ b, ProjectiveScale Q e b x y := by
  obtain ⟨_,rad,row⟩ := a
  obtain ⟨b,rb,_,w,m,me,t,rw⟩ := radial_scale p nx rad
  exact ⟨b,rb,_,w,m,me,t,fun q => (rw q).trans (row q)⟩

theorem along_exchange (r : ReturnsAt K e f o)
    (sx : Cycle.Exchange (Links K) e f x u) (sy : Cycle.Exchange (Links K) e f y v)
    (xy : ProjectiveScale (Links K) e a x y) (first : K x u e) : K y v e := by
  have p := r.spine
  have xu := (unit_iff_perp r (x:=x) (y:=u)
    (fun t => (exchange_adjoint p sx sx t).mpr)).mp first
  have yv := scaled_perp p xu xy ((exchange_scale p sx sy _).mp xy)
  exact Range.copy_entry r (r.1.1 v) (pair_zero_left p v) yv

theorem along_product (r : ReturnsAt K e f o)
    (sx : Cycle.Exchange (Links K) e f x u) (sy : Cycle.Exchange (Links K) e f y v)
    (tx : Cycle.Plane (Links K) e f o x z) (ty : Cycle.Plane (Links K) e f o y w)
    (xy : ProjectiveScale (Links K) e a x y) (second : K z u e) : K w v e := by
  have p := r.spine
  have zu := (unit_iff_perp r (fun t => (mixed_self p sx tx t).mp)).mp second
  have wv := scaled_perp p zu (plane_scale p tx ty xy) ((exchange_scale p sx sy _).mp xy)
  exact Range.copy_entry r (r.1.1 v) (pair_zero_left p v) wv

theorem joint_radius (r : ReturnsAt K e f o) (roots : CentreRoots K) (ww : K w w d) :
    ∃ x y z, K x x d ∧ Cycle.Exchange (Links K) e f x z ∧
      Cycle.Plane (Links K) e f o x y ∧ K x z e ∧ K y z e := by
  obtain ⟨a,b,c,na,ha,ta,left,right⟩ := (cell_selection r).mpr roots
  obtain ⟨_,x,sx,xx⟩ := move_radius r na ww
  obtain ⟨z,hx⟩ := exchange_total r.spine x
  obtain ⟨y,tx⟩ := plane_total r.spine x
  exact ⟨x,y,z,xx,hx,tx,along_exchange r ha hx sx left,along_product r ha hx ta tx sx right⟩

theorem signed_product (r : ReturnsAt K e f o)
    (s : Cycle.Exchange (Links K) e f x u) (t : Cycle.Plane (Links K) e f o x y) :
    Dual (Links K) e false y u e ↔ K y u e :=
  (negative_iff_perp r (fun a => (mixed_self r.spine s t a).mp)).trans
    (unit_iff_perp r (fun a => (mixed_self r.spine s t a).mp)).symm

#print axioms along_scale
#print axioms along_exchange
#print axioms along_product
#print axioms joint_radius
#print axioms signed_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RayCycle
