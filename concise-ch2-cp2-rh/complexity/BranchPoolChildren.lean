import BranchPoolExact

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

/-- Both roots inherit the same mark. They are
    distinct on the next level. A sparse inherited marking
    therefore has no positive parent. -/
theorem branch_pool_children (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let sparse := fun d R (F : (X → X → Prop) → Prop) =>
      ∀ A B, level d R A → level d R B → F A → F B → equal A B
    let siblings := fun (F : (X → X → Prop) → Prop) U => F (ReadThrough Q U U)
    ∀ d m, rc_count Q e o d → IntrinsicSum Q d d m → ∀ R,
      (∀ A, level d R A → ∃ U V, level m R U ∧ level m R V ∧ root A U ∧ root A V ∧
        ¬ equal U V ∧ ∀ W, root A W → equal U W ∨ equal V W) ∧
      ∀ F, binary d R F → binary m R (siblings F) ∧
        (finds m R (siblings F) ↔ finds d R F) ∧
        (sparse m R (siblings F) ↔ ¬ finds d R F) := by
  intro equal move stage level stable binary finds root sparse siblings
  intro d m hd step R
  obtain ⟨lift,get,_⟩ := branch_orientation w ee face turn
  have project := branch_project w d m hd step R
  have roots (A : X → X → Prop) (a : level d R A) :
      ∃ U V, level m R U ∧ level m R V ∧ root A U ∧ root A V ∧
        ¬ equal U V ∧ ∀ W, root A W → equal U W ∨ equal V W := by
    have live := branch_last Q e o d R A a
    have first := get A live
    obtain ⟨other,diff⟩ := branch_exchange w ee face sq miss _ first.1
    have second : root A (ReadThrough Q (lift A) (Links K)) :=
      ⟨other.1,fun i j => (other.2 i j).trans (first.2 i j)⟩
    have up (U : X → X → Prop) (u : root A U) : level m R U :=
      (project U).mpr ⟨u.1,branch_change Q e o d R A _ a (fun i j => (u.2 i j).symm)⟩
    exact ⟨_,_,up _ first,up _ second,first,second,diff,branch_cover w ee A _ _ live first second diff⟩
  refine ⟨roots,?_⟩
  intro F f
  have push (A U : X → X → Prop) (p : F A) (u : root A U) : siblings F U :=
    (f.1 _ A u.2).mpr p
  have down : finds m R (siblings F) → finds d R F := by
    rintro ⟨U,u,p⟩
    exact ⟨_,((project U).mp u).2,p⟩
  refine ⟨⟨fun U V eq => f.1 _ _ (branch_product_congr (Q:=Q) eq eq),
    fun U u => f.2 _ ((project U).mp u).2⟩,⟨down,?_⟩,?_,?_⟩
  · rintro ⟨A,a,p⟩
    obtain ⟨U,_,u,_,s,_⟩ := roots A a
    exact ⟨U,u,push A U p s⟩
  · rintro one ⟨A,a,p⟩
    obtain ⟨U,V,u,v,s,h,ne,_⟩ := roots A a
    exact ne (one U V u v (push A U p s) (push A V p h))
  exact fun no U _ u _ p _ => (no (down ⟨U,u,p⟩)).elim

#print axioms branch_pool_children
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
