import BranchScaleReturn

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

/-- The table of marks before a cut agrees exactly when
    the marks at all those positions agree. Its successor requires
    just the preceding table and the new parent. -/
theorem branch_scale_prefix (w : rw_marked Q e o f M D P) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let mix := fun (C : (((X → X → Prop) → Prop) → Prop)) (Y Z V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, C F → C G → equal (Y F) (Y G) → equal (Z F) (Z G) → equal (V F) (V G)
    let positions := fun d R (I : X → (X → X → Prop) → Prop) =>
      (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
      (∀ U, level d R U ↔ ∃ i, I i U) ∧
      ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
        ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
    let prefixMark := fun (I : X → (X → X → Prop) → Prop) i
        (F : (X → X → Prop) → Prop) a (_ : X) => ro_less Q e o a i ∧ ∃ A, I a A ∧ F A
    ∀ d R I, positions d R I → ∀ i,
      (∀ F G, binary d R F → binary d R G → (equal (prefixMark I i F) (prefixMark I i G) ↔
        ∀ a A, I a A → ro_less Q e o a i → (F A ↔ G A))) ∧
      (rc_count Q e o i → ∀ j, IntrinsicSum Q i e j → ∀ U, I i U →
        mix (binary d R) (prefixMark I i) (fun F _ _ => F U) (prefixMark I j)) := by
  intro equal move stage level stable binary mix positions prefixMark
  intro d R I pos
  have test (i : X) (F : (X → X → Prop) → Prop) (f : binary d R F)
      (a : X) (A : X → X → Prop) (idx : I a A) (lt : ro_less Q e o a i) :
      prefixMark I i F a e ↔ F A := by
    refine ⟨?_,fun yes => ⟨lt,A,idx,yes⟩⟩
    rintro ⟨_,U,u,yes⟩
    exact (f.1 U A (((pos.2.2 a U u).2.2 a A idx).mp am_refl)).mp yes
  have pass (i : X) (F G : (X → X → Prop) → Prop) (f : binary d R F) (g : binary d R G) :
      equal (prefixMark I i F) (prefixMark I i G) ↔
        ∀ a A, I a A → ro_less Q e o a i → (F A ↔ G A) := by
    constructor
    · intro same a A u lt
      exact (test i F f a A u lt).symm.trans ((same a e).trans (test i G g a A u lt))
    intro agree a _
    constructor
    · rintro ⟨lt,A,u,y⟩
      exact ⟨lt,A,u,(agree a A u lt).mp y⟩
    rintro ⟨lt,A,u,y⟩
    exact ⟨lt,A,u,(agree a A u lt).mpr y⟩
  intro i
  refine ⟨pass i,?_⟩
  intro hi j ij U u F G f g same last
  refine (pass j F G f g).mpr ?_
  intro a A idx lt
  rcases branch_cut_successor w hi ij (pos.2.2 a A idx).1 lt with low|eq
  · exact (pass i F G f g).mp same a A idx low
  have au := ((pos.2.2 a A idx).2.2 i U u).mp eq
  exact (f.1 A U au).trans ((last e e).trans (g.1 A U au).symm)

#print axioms branch_scale_prefix
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
