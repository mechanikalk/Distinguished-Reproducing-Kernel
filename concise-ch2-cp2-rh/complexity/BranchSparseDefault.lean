import BranchSparseSkip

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

/-- On a blank return use a fixed eligible parent. On a live
    return the table already is the chosen parent. This comparison
    quantifies over every agreeing version of the returned table. -/
theorem branch_sparse_default (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ i j, Q i j ↔ Links L i j)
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
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let sparse := fun d R (F : (X → X → Prop) → Prop) =>
      ∀ A B, level d R A → level d R B → F A → F B → equal A B
    let skip := fun A (F : (X → X → Prop) → Prop) U => F U ∧ ¬ equal A U
    let raw := fun d R (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ A i j
    let reserve := fun (A T : X → X → Prop) i j => T i j ∨ blank T ∧ A i j
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R → ∀ A, level d R A → ∀ F, binary d R F →
        sparse d R (skip A F) → ∀ T, equal (raw d R (skip A F)) T →
          level d R (reserve A T) ∧ (finds d R F → F (reserve A T)) := by
  intro equal move stage level stable binary finds blank sparse skip
  intro raw reserve
  intro t n d two power R r A a F f one T eq
  have valid := (branch_sparse_skip w ee d R A a).1 F f
  have rawTest := branch_sparse_native w ee back face sq miss turn t n d two power R r _ valid
  obtain ⟨pick,rule⟩ := branch_uniform_choice w ee back face sq miss turn t n d two power
  obtain ⟨b,find,_⟩ := rule R _ r valid
  rcases valid.2 _ b with x|no
  · have atB := rawTest.2.2.2 _ b x one
    have backTo : equal T (pick R (skip A F)) :=
      fun i j => (eq i j).symm.trans (atB i j)
    obtain ⟨j,hit⟩ := (branch_identify w ee (branch_last Q e o d R _ b)).1
    have same : equal (pick R (skip A F)) (reserve A T) := by
      intro i k
      refine ⟨fun h => .inl ((backTo i k).mpr h),?_⟩
      rintro (h|h)
      · exact (backTo i k).mp h
      exact (h.1 e j ((backTo e j).mpr hit)).elim
    exact ⟨branch_change Q e o d R _ _ b same,fun _ => (f.1 _ _ same).mp x.1⟩
  have empty := rawTest.2.2.1.mpr (fun h => no (find.mpr h))
  have z : blank T := fun i j h => empty i j ((eq i j).mpr h)
  have same : equal A (reserve A T) := by
    intro i j
    refine ⟨fun p => .inr ⟨z,p⟩,?_⟩
    rintro (p|p)
    · exact (z i j p).elim
    exact p.2
  refine ⟨branch_change Q e o d R _ _ a same,?_⟩
  rintro ⟨U,u,x⟩
  have au := ((branch_table_test w ee d R A a).2 U u).resolve_right
    (fun apart => no (find.mpr ⟨U,u,x,apart⟩))
  exact (f.1 _ _ same).mp ((f.1 _ _ au).mpr x)

#print axioms branch_sparse_default
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
