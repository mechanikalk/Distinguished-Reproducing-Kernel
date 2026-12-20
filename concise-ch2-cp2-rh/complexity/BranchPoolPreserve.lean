import BranchPoolIndex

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

/-- The two presentations induce exactly the same
    agreement on markings. This holds on all independent inputs
    and does not suppose an orientation is available on input. -/
theorem branch_pool_preserve (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → (F U ↔ G U)
    let raw := fun d R (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ A i j
    let siblings := fun (F : (X → X → Prop) → Prop) U => F (ReadThrough Q U U)
    let bothChildren := fun m R F => raw m R (siblings F)
    ∀ d m, rc_count Q e o d → IntrinsicSum Q d d m → ∀ R F G, binary d R F → binary d R G →
      (equal (bothChildren m R F) (bothChildren m R G) ↔ sameOn d R F G) ∧
      (equal (raw d R F) (raw d R G) ↔ sameOn d R F G) := by
  intro equal move stage level stable binary sameOn raw siblings bothChildren
  intro d m hd step R F G f g
  have indexed := branch_pool_index w ee d m hd step R
  have roots := (branch_pool_children w ee face sq miss turn d m hd step R).1
  have common (b : X) (P T : (X → X → Prop) → Prop) (law : sameOn b R P T) :
      equal (raw b R P) (raw b R T) := by
    intro i j
    constructor
    · rintro ⟨U,u,p,hit⟩
      exact ⟨U,u,(law U u).mp p,hit⟩
    rintro ⟨U,u,p,hit⟩
    exact ⟨U,u,(law U u).mpr p,hit⟩
  refine ⟨⟨?_,?_⟩,⟨?_,common d F G⟩⟩
  · intro eq A a
    obtain ⟨U,_,_,_,u,_⟩ := roots A a
    obtain ⟨j,_,read⟩ := (indexed A a).2 U u
    exact (read F f).symm.trans ((eq e j).trans (read G g))
  · intro same
    exact common m _ _ (fun U u => same _ (((branch_project w d m hd step R U).mp u).2))
  intro eq A a
  obtain ⟨j,_,read⟩ := (indexed A a).1
  exact (read F f).symm.trans ((eq e j).trans (read G g))

#print axioms branch_pool_preserve
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
