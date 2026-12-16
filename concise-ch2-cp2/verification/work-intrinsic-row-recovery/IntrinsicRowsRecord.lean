import IntrinsicRowsTable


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

theorem ir_present (h : ir_table K) :
    ∃ (Y : Type) (R : Y → Y → Prop) (G : X → Y → Prop) (E F O : Y),
      Bridge (Links K) R G ∧ (∀ a b, SameRow R a b → a=b) ∧
      Start R E F O ∧ rl_round R E O ∧ ir_carry G K (Dual R E true) := by
  obtain ⟨e,o,g,c,eq⟩ := h
  obtain ⟨p,Y,R,G,E,F,O,d,sep,de,_,st,rep⟩ := ir_iff.mp ⟨g,c⟩
  have s : DistinctAxis R E := fun _ k => sep _ _ k
  exact ⟨Y,R,G,E,F,O,d,sep,st,rep,fun dx dy dz =>
    (eq _ _ _).trans (ir_carry_dual p s d de true dx dy dz)⟩

/-- A constant row at an isolated origin and inhabited diagonal
    suffice for all finite recording depths. -/
theorem ir_write (z : Origin (Links K) o) (row : ConstantRow K o e)
    (diag : ∀ x, ∃ y, K x x y) (n : Nat) (P : Prop) (hp : P) :
    fold_record K n P := by
  have u : AtUnit K e := ⟨o,z,row o⟩
  induction n with
  | zero => exact hp
  | succ n ih =>
    have bit : VerifiedBit K (fold_record K n P) :=
      ⟨e,⟨.inr u,⟨fun _ => u,fun _ => ih⟩⟩,u⟩
    refine ⟨e,.inr ⟨o,o,z,z,row o⟩,⟨.inr u,⟨fun _ => u,fun _ => bit⟩⟩,u,?_⟩
    rintro S ⟨⟨x,sx⟩,fixed⟩
    obtain ⟨a,kx⟩ := diag x
    obtain ⟨b,ke⟩ := diag e
    have so := (fixed o).mpr ⟨x,.inl sx,e,a,o,x,row o,kx,row o,kx,row x⟩
    exact (fixed e).mpr ⟨e,.inr ⟨o,o,so,so,row o⟩,b,b,e,e,ke,ke,ke,ke,ke⟩

theorem ir_fold (h : ir_table K) (n : Nat) (P : Prop) : fold_record K n P ↔ P := by
  obtain ⟨e,o,g,c,eq⟩ := h
  have row : ConstantRow K o e := fun t => (eq o t e).mpr ((ir_mark g c).2.1 t)
  have diag (x : X) : ∃ y, K x x y := by
    obtain ⟨a,_,u,_⟩ := (ir_read g c).2 x x
    exact ⟨a,(eq x x _).mpr u⟩
  exact ⟨fold_read _ _,ir_write g.2.1 row diag _ _⟩

#print axioms ir_present
#print axioms ir_write
#print axioms ir_fold
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
