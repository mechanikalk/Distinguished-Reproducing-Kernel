import BranchSpanSerial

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

/-- A family of eligible tables can be tested for membership up
    to agreement. Delete an indexed value at a time. Closing
    under changes of name leaves the count unchanged. -/
theorem branch_span_members (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let indexed := fun d (F : (X → X → Prop) → Prop) =>
      ∃ I : X → (X → X → Prop) → Prop,
        (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
        (∀ U, F U ↔ ∃ i, I i U) ∧
        ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
          ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
    let represented := fun (S : ((X → X → Prop) → Prop)) A => ∃ U, S U ∧ equal A U
    ∀ m S k, rc_count Q e o k → ∀ T, indexed k T → (∀ A, T A → level m S A) →
      binary m S (represented T) ∧ indexed k (fun A => level m S A ∧ represented T A) := by
  intro equal move stage level stable binary indexed represented
  intro m S k hk T idx valid
  have dec (A : X → X → Prop) (a : level m S A) : represented T A ∨ ¬ represented T A := by
    refine rc_induct hk (fun i => ∀ j, SameRow Q i j → ∀ U, indexed j U →
      (∀ B, U B → level m S B) → represented U A ∨ ¬ represented U A)
      ?_ ?_ k am_refl T idx valid
    · intro i io j ij U num _
      refine .inr ?_
      rintro ⟨B,u,_⟩
      obtain ⟨I,_,onto,faith⟩ := num
      obtain ⟨l,v⟩ := (onto B).mp u
      have low := (faith l B v).2.1
      exact (branch_bounds w l (faith l B v).1).1.2
        (ro_lt_rows w low am_refl (am_trans (am_rev ij) io))
    intro i l hi ih step j lj U num inside
    have hj := branch_count_row w (rc_succ hi step) lj
    have live : ∃ B, U B := by
      obtain ⟨I,full,onto,_⟩ := num
      obtain ⟨B,b⟩ := full i hi (ro_lt_rows w (roc_next w step) am_refl lj)
      exact ⟨B,(onto B).mpr ⟨i,b⟩⟩
    obtain ⟨B,b⟩ := live
    rcases (branch_table_test w ee m S A a).2 B (inside B b) with yes|no
    · exact .inl ⟨B,b,yes⟩
    obtain ⟨p,_,pj,small⟩ := branch_delete w j hj U num B b
    rcases ih p (rc_injective w step pj lj) _ small (fun D u => inside D u.1) with hit|none
    · obtain ⟨D,u,same⟩ := hit
      exact .inl ⟨D,u.1,same⟩
    refine .inr ?_
    rintro ⟨D,u,same⟩
    exact none ⟨D,⟨u,fun eq => no (fun x y => (same x y).trans (eq x y).symm)⟩,same⟩
  refine ⟨⟨?_,dec⟩,?_⟩
  · intro A B eq
    constructor
    · rintro ⟨U,u,au⟩
      exact ⟨U,u,fun x y => (eq x y).symm.trans (au x y)⟩
    rintro ⟨U,u,bu⟩
    exact ⟨U,u,fun x y => (eq x y).trans (bu x y)⟩
  obtain ⟨I,full,onto,faith⟩ := branch_wire_close Q e o k T idx
  refine ⟨I,full,?_,faith⟩
  intro A
  refine Iff.trans ?_ (onto A)
  refine ⟨fun hit => hit.2,?_⟩
  rintro ⟨B,t,eq⟩
  exact ⟨branch_change Q e o m S _ _ (valid B t) (fun x y => (eq x y).symm),B,t,eq⟩

#print axioms branch_span_members
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
