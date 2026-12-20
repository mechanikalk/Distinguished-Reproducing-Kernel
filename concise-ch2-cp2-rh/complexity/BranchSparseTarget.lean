import BranchSparseBound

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

/-- A requested cell has a fixed candidate before the marks are
    given. Its square is the only parent the cell can read. The
    orientation test and eligibility are independent of the input. -/
theorem branch_sparse_target (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ i j, Q i j ↔ Links L i j)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let target := fun S i j u v =>
      ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let orients := fun (lift : ((X → X → Prop) → X → X → Prop)) =>
      (∀ A, SameViews Q A → root A (lift A)) ∧
      ∀ A B, SameViews Q A → SameViews Q B → (equal (lift A) (lift B) ↔ equal A B)
    let stream := fun d R (lift : (X → X → Prop) → X → X → Prop)
        (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ lift A i j
    let square := fun U => ReadThrough Q U U
    ∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
      ∀ R lift, orients lift → ∀ i j F, stable F →
        (stream d R lift F i j ↔ level m R (target Q i j) ∧
          lift (square (target Q i j)) i j ∧ F (square (target Q i j))) := by
  intro equal move stage level stable target root orients stream square
  intro d m hd dd R lift up i j F f
  let T := target Q i j
  have hit := ((branch_query w ee back face sq miss Q (views_self Q) i j).2.1 i
    (fun _ => Iff.rfl)).2
  constructor
  · rintro ⟨A,a,x,h⟩
    have live := branch_last Q e o d R A a
    have child := up.1 A live
    have eq : equal T (lift A) := (hit _ child.1).mp h
    have top := (branch_root_level w d m hd dd R (lift A) A child).mpr a
    have atT := branch_change Q e o m R _ T top (fun u v => (eq u v).symm)
    have p := (branch_project w d m hd dd R T).mp atT
    have same : equal (square T) A :=
      fun u v => (branch_product_congr (Q:=Q) eq eq u v).trans (child.2 u v)
    have lifted := (up.2 (square T) A (branch_last Q e o d R _ p.2) live).mpr same
    exact ⟨atT,(lifted i j).mpr h,(f _ A same).mpr x⟩
  rintro ⟨t,h,x⟩
  exact ⟨square T,((branch_project w d m hd dd R T).mp t).2,x,h⟩

#print axioms branch_sparse_target
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
