import BranchSection

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q M D P R S T : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c d n t u v x y z : X}

variable {A B U V W : X → X → Prop} {i j k m : X}
variable {F G H : (X → X → Prop) → Prop} {l p q h : X}
variable {Y Z C E : X → X → Prop}

/-- Read the unique transition by its entries. All equivalent source
    and target names give the same resulting table. -/
theorem branch_solve (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let edge := fun R S A => SameViews Q A ∧ equal (ReadThrough Q R A) S
    let solve := fun A Z i j => ∃ Y, edge A Z Y ∧ Y i j
    ∀ A Z, SameViews Q A → SameViews Q Z →
      edge A Z (solve A Z) ∧ (∀ Y, edge A Z Y ↔ equal (solve A Z) Y) ∧
      ∀ B W, equal A B → equal Z W → equal (solve A Z) (solve B W) := by
  intro equal edge solve A Z a z
  obtain ⟨U,u,only⟩ := (branch_edge w ee).1 A Z a z
  have read : equal U (solve A Z) := by
    intro i j
    constructor
    · exact fun hit => ⟨U,u,hit⟩
    rintro ⟨Y,y,hit⟩
    exact ((only Y).mp y i j).mpr hit
  have canonical (Y : X → X → Prop) : edge A Z Y ↔ equal (solve A Z) Y :=
    (only Y).trans ⟨fun h i j => (read i j).symm.trans (h i j),
      fun h i j => (read i j).trans (h i j)⟩
  refine ⟨(only _).mpr read,canonical,?_⟩
  intro B W ab zw i j
  have move (Y : X → X → Prop) := branch_product_congr (Q:=Q) ab (show equal Y Y from fun _ _ => Iff.rfl)
  constructor
  · rintro ⟨Y,⟨s,h⟩,hit⟩
    exact ⟨Y,⟨s,fun x y => (move Y x y).symm.trans ((h x y).trans (zw x y))⟩,hit⟩
  rintro ⟨Y,⟨s,h⟩,hit⟩
  exact ⟨Y,⟨s,fun x y => (move Y x y).trans ((h x y).trans (zw x y).symm)⟩,hit⟩

/-- Solving for a specified earlier output stays at that depth.
    The inverse of a return to the unit is another such return. -/
theorem branch_solve_depth (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let edge := fun R S A => SameViews Q A ∧ equal (ReadThrough Q R A) S
    let solve := fun A Z i j => ∃ Y, edge A Z Y ∧ Y i j
    ∀ q, rc_count Q e o q → ∀ R A Z, level q Q A → level q R Z →
      level q R (solve A Z) ∧ equal (ReadThrough Q A (solve A Z)) Z := by
  intro equal move stage level edge solve q hq R A Z a z
  have ha := branch_last Q e o q Q A a
  have hz := branch_last Q e o q R Z z
  obtain ⟨s,only,_⟩ := branch_solve w ee A Z ha hz
  obtain ⟨B,b,inv,_⟩ := branch_transitive w ee q Q A Q a (branch_unit_return w q hq)
  have bz := (branch_terminal_product w ee q Q R B Z b z R).mpr
    (fun _ _ => views_through z.1 (fun _ => Iff.rfl))
  have eq := branch_product_congr (Q:=Q) inv.2 (show equal Z Z from fun _ _ => Iff.rfl)
  have f : edge A Z (ReadThrough Q B Z) :=
    ⟨views_product w.1 inv.1 hz,fun i j => (views_associate ha inv.1 hz w.1 i j).symm.trans
      ((eq i j).trans (views_through hz (fun _ => Iff.rfl)))⟩
  exact ⟨branch_change Q e o q R _ _ bz (fun i j => ((only _).mp f i j).symm),s.2⟩

#print axioms branch_solve
#print axioms branch_solve_depth
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
