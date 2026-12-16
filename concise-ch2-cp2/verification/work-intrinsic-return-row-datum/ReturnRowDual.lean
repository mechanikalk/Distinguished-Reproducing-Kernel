import ReturnRowSolution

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

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}
/-- The central reversal is intrinsic to the rows of any relation. -/
theorem rw_opposite (d : Bridge Q R F) (dx : F x E) (dy : F y I)
    (h : mg_opposite Q x y) : mg_opposite R E I := by
  obtain ⟨M,c,⟨a,b,ab,ne⟩,xy⟩ := h
  obtain ⟨p,da⟩ := d.left a
  obtain ⟨q,db⟩ := d.left b
  exact ⟨_,mg_center_push d c,⟨p,q,⟨a,b,da,ab,db⟩,fun t =>
    ne ((ir_push_row d da db).mpr t)⟩,⟨x,y,dx,xy,dy⟩⟩

theorem rw_other_across (d : Bridge Q R F) : Bridge (mg_other Q) (mg_other R) F := by
  refine ⟨d.left,d.right,?_⟩
  intro x y u v dx dy
  constructor
  · rintro ⟨t,m,z⟩
    obtain ⟨w,dt⟩ := d.left t
    exact ⟨w,rw_opposite d dy dt m,(d.edge dx dt).mp z⟩
  rintro ⟨w,m,z⟩
  obtain ⟨t,dt⟩ := d.right w
  exact ⟨t,rw_opposite d.flip dy dt m,(d.edge dx dt).mpr z⟩

theorem rw_dual (sol : rw_solution Q e K L) :
    rw_solution (mg_other Q) e K L ∧
    ((Equivalent Q (Links K) ∧ Equivalent (mg_other Q) (Links L)) ∨
     (Equivalent Q (Links L) ∧ Equivalent (mg_other Q) (Links K))) := by

  obtain ⟨Y,R,G,E,O,A,side,de,law,a,u,v⟩ := sol
  obtain ⟨_,st⟩ := ev_forward (rf_forward law).1
  have ok := pure_datum st (cor_full law st)
  have fr := (pure_frame st).mp (cor_full law st)
  have eq := mg_other_eq ok fr
  have pair := mg_links st a
  rcases side with d|d
  · have flip := rw_other_across d
    have rev : Bridge (mg_other Q) (po_flip R O) G :=
      ⟨d.left,d.right,fun l j => (flip.edge l j).trans (eq _ _)⟩
    have b : Bridge (mg_other Q) (rf_other R A) G :=
      ⟨d.left,d.right,fun l j => (rev.edge l j).trans (pure_lift_cycle st a _ _)⟩
    exact ⟨⟨Y,R,G,E,O,A,.inr b,de,law,a,u,v⟩,.inl ⟨mg_cells d u pair.1,mg_cells rev v pair.2⟩⟩
  have rev : Bridge Q (po_flip R O) G :=
    ⟨d.left,d.right,fun l j => (d.edge l j).trans (pure_lift_cycle st a _ _).symm⟩
  have opp : Bridge Q (mg_other R) G :=
    ⟨d.left,d.right,fun l j => (rev.edge l j).trans (eq _ _).symm⟩
  have flip := rw_other_across opp
  have b : Bridge (mg_other Q) R G :=
    ⟨d.left,d.right,fun l j => (flip.edge l j).trans (mg_involutive ok _ _)⟩
  exact ⟨⟨Y,R,G,E,O,A,.inl b,de,law,a,u,v⟩,.inr ⟨mg_cells rev v pair.2,mg_cells b u pair.1⟩⟩

theorem rw_same_solution (sol : rw_solution Q e K L) (eq : Equivalent D Q) :
    rw_solution D e K L := by
  obtain ⟨Y,R,G,E,O,A,side,de,law,a,u,v⟩ := sol
  have lift {S : Y → Y → Prop} (b : Bridge Q S G) : Bridge D S G :=
    ⟨b.left,b.right,fun i j => (eq _ _).trans (b.edge i j)⟩
  exact ⟨Y,R,G,E,O,A,side.imp lift lift,de,law,a,u,v⟩

/-- Complete fiber of the fixed ordered tables over contact relations. -/
theorem rw_fibre (sol : rw_solution Q e K L) :
    rw_solution D e K L ↔ Equivalent D Q ∨ Equivalent D (mg_other Q) := by
  have pair := rw_dual sol
  refine ⟨?_,fun a => a.elim (rw_same_solution sol) (rw_same_solution pair.1)⟩
  intro other
  have via {R S : X → X → Prop} (a : Equivalent D R) (b : Equivalent S R) :
      Equivalent D S := fun x y => (a x y).trans (b x y).symm
  rcases (rw_dual other).2 with ⟨a,_⟩|⟨b,_⟩
  · exact pair.2.elim (fun u => .inl (via a u.1)) (fun u => .inr (via a u.2))
  exact pair.2.elim (fun u => .inr (via b u.2)) (fun u => .inl (via b u.1))


theorem rw_twice_other (s : rw_solution Q e K L) :
    ¬ Equivalent Q (mg_other Q) ∧ Equivalent (mg_other (mg_other Q)) Q := by
  obtain ⟨h,c⟩ := rw_read s
  obtain ⟨Y,R,F,d,sep⟩ := rw_construct (rw_sym h) c
  obtain ⟨E,de⟩ := d.left e
  obtain ⟨_,_,_,_,_,t,_⟩ := rw_on d de sep h
  have ok := pure_iff.mpr ⟨_,_,_,t⟩
  have b := rw_other_across d
  constructor
  · intro eq
    apply mg_distinct ok
    intro u v
    obtain ⟨x,dx⟩ := d.right u
    obtain ⟨y,dy⟩ := d.right v
    exact (d.edge dx dy).symm.trans ((eq x y).trans (b.edge dx dy))
  intro x y
  obtain ⟨_,dx⟩ := d.left x
  obtain ⟨_,dy⟩ := d.left y
  exact ((rw_other_across b).edge dx dy).trans
    ((mg_involutive ok _ _).trans (d.edge dx dy).symm)

theorem rw_symmetries (s : rw_solution Q e K L) :
    Bridge (mg_other Q) (mg_other Q) D ↔ Bridge Q Q D := by
  refine ⟨?_,rw_other_across⟩
  intro b
  have t := (rw_twice_other s).2
  exact ⟨b.left,b.right,fun i j =>
    (t _ _).symm.trans (((rw_other_across b).edge i j).trans (t _ _))⟩

#print axioms rw_opposite
#print axioms rw_other_across
#print axioms rw_dual
#print axioms rw_same_solution
#print axioms rw_fibre
#print axioms rw_twice_other
#print axioms rw_symmetries
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
