import BranchFreshReturn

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

/-- Choose witnesses uniformly on an indexed family with a definite
    agreement test. At each step retain one witness for the entire
    set of agreeing tables removed and use the earlier selector elsewhere. -/
theorem branch_wire_select (w : rw_marked Q e o f M D P) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let indexed := fun d (F : (X → X → Prop) → Prop) =>
      ∃ I : X → (X → X → Prop) → Prop,
        (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
        (∀ U, F U ↔ ∃ i, I i U) ∧
        ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
          ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
    let selectsAt := fun (S : ((X → X → Prop) → Prop)) (B : (X → X → Prop) → (X → X → Prop) → Prop)
        (get : ((X → X → Prop) → X → X → Prop)) =>
      (∀ A, S A → ∃ T, B A T ∧ equal (get A) T) ∧
      ∀ A U, S A → S U → equal A U → equal (get A) (get U)
    ∀ d, rc_count Q e o d → ∀ S, indexed d S →
      (∀ A U, S A → S U → equal A U ∨ ¬ equal A U) →
      ∀ B : (X → X → Prop) → (X → X → Prop) → Prop,
        (∀ A, S A → ∃ T, B A T) →
        (∀ A U T, S A → S U → equal A U → B A T → B U T) →
        ∃ get, selectsAt S B get := by
  intro equal indexed selectsAt d hd
  refine rc_induct hd (fun i => ∀ j, SameRow Q i j → ∀ S, indexed j S →
    (∀ A U, S A → S U → equal A U ∨ ¬ equal A U) →
    ∀ B : (X → X → Prop) → (X → X → Prop) → Prop,
      (∀ A, S A → ∃ T, B A T) →
      (∀ A U T, S A → S U → equal A U → B A T → B U T) →
      ∃ get, selectsAt S B get) ?_ ?_ d am_refl
  · intro i io j ij S s Btest B _ _
    refine ⟨fun A => A,?_,fun _ _ _ _ eq => eq⟩
    intro A a
    obtain ⟨I,_,onto,faith⟩ := s
    obtain ⟨k,h⟩ := (onto A).mp a
    obtain ⟨hk,lt,_⟩ := faith k A h
    exact (branch_lower w (rc_null am_refl) hk
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) k).1
      (ro_lt_rows w lt am_refl (am_trans (am_rev ij) io))).elim
  intro i k hi prev step j kj S s test B total carry
  have hj := branch_count_row w (rc_succ hi step) kj
  have member : ∃ A, S A := by
    obtain ⟨I,full,onto,_⟩ := s
    obtain ⟨A,a⟩ := full i hi (ro_lt_rows w (roc_next w step) am_refl kj)
    exact ⟨A,(onto A).mpr ⟨i,a⟩⟩
  obtain ⟨A,a⟩ := member
  obtain ⟨T,t⟩ := total A a
  obtain ⟨p,_,pj,small⟩ := branch_delete w j hj S s A a
  obtain ⟨get,hit,keep⟩ := prev p (rc_injective w step pj kj)
    (fun U => S U ∧ ¬ equal A U) small
    (fun U V u v => test U V u.1 v.1) B (fun U u => total U u.1)
    (fun U V W u v => carry U V W u.1 v.1)
  let gate := fun U => branch_gate X (equal A U) (equal A U) T (get U) T (get U)
  refine ⟨fun U x y => (equal A U ∧ T x y) ∨ (¬ equal A U ∧ get U x y),?_,?_⟩
  · intro U u
    rcases test A U a u with yes|no
    · exact ⟨T,carry A U T a u yes t,(gate U).1 yes⟩
    obtain ⟨V,v,eq⟩ := hit U ⟨u,no⟩
    exact ⟨V,v,fun x y => ((gate U).2.1 no x y).trans (eq x y)⟩
  intro U V u v eq
  have same : equal A U ↔ equal A V :=
    ⟨fun h x y => (h x y).trans (eq x y),fun h x y => (h x y).trans (eq x y).symm⟩
  rcases test A U a u with yes|no
  · exact fun x y => ((gate U).1 yes x y).trans ((gate V).1 (same.mp yes) x y).symm
  exact (branch_gate X (equal A U) (equal A V) T (get U) T (get V)).2.2
    same (fun _ _ => Iff.rfl) (keep U V ⟨u,no⟩ ⟨v,fun h => no (same.mpr h)⟩ eq)

#print axioms branch_wire_select
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
