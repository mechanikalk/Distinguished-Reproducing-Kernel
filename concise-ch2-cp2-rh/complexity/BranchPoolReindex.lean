import BranchPoolParents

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

/-- At the level of entries, either presentation
    can be obtained from the other by a fixed reassignment of
    cells and empty positions, with no decisions about the marks. -/
theorem branch_pool_reindex (w : rw_marked Q e o f M D P) (ee : Q e e)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e)
    (turn : ∃ I, SameViews Q I ∧ ∀ i j, ReadThrough Q I I i j ↔ Links K i j) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let raw := fun d R (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ A i j
    let siblings := fun (F : (X → X → Prop) → Prop) U => F (ReadThrough Q U U)
    let bothChildren := fun m R F => raw m R (siblings F)
    ∀ d m, rc_count Q e o d → IntrinsicSum Q d d m → ∀ R, SameViews Q R →
      (∀ i j, (∀ F, binary d R F → ¬ raw d R F i j) ∨
        ∃ k, Contact.A Q e k ∧ ∀ F, binary d R F → (raw d R F i j ↔ bothChildren m R F e k)) ∧
      (∀ i j, (∀ F, binary d R F → ¬ bothChildren m R F i j) ∨
        ∃ k, Contact.A Q e k ∧ ∀ F, binary d R F → (bothChildren m R F i j ↔ raw d R F e k)) := by
  intro equal move stage level stable binary raw siblings bothChildren
  intro d m hd step R r
  obtain ⟨pair,lifted⟩ := branch_pool_children w ee face sq miss turn d m hd step R
  have locate := branch_pool_index w ee d m hd step R
  constructor
  · intro i j
    rcases branch_pool_cell w ee d hd R r i j with no|⟨A,a,hit⟩
    · exact .inl (fun F _ => no F)
    obtain ⟨U,_,_,_,u,_⟩ := pair A a
    obtain ⟨k,axis,read⟩ := (locate A a).2 U u
    exact .inr ⟨k,axis,fun F f => (hit F f.1).trans (read F f).symm⟩
  intro i j
  rcases branch_pool_cell w ee m (branch_add w hd hd step) R r i j with no|⟨U,u,hit⟩
  · exact .inl (fun F _ => no _)
  obtain ⟨k,axis,read⟩ := (locate _ ((branch_project w d m hd step R U).mp u).2).1
  exact .inr ⟨k,axis,fun F f => (hit _ (lifted F f).1.1).trans (read F f).symm⟩

#print axioms branch_pool_reindex
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
