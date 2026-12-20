import BranchSpanBit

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

/-- Select an entire listing for each member of an indexed family.
    Agreeing names take pointwise agreeing listings. At each deletion
    the same listing serves all names of the removed table. -/
theorem branch_span_select (w : rw_marked Q e o f M D P) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let indexed := fun d (F : (X → X → Prop) → Prop) =>
      ∃ I : X → (X → X → Prop) → Prop,
        (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
        (∀ U, F U ↔ ∃ i, I i U) ∧
        ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
          ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
    ∀ d, rc_count Q e o d → ∀ S, indexed d S →
      (∀ A U, S A → S U → equal A U ∨ ¬ equal A U) →
      ∀ B : (X → X → Prop) → ((X → X → Prop) → X → X → Prop) → Prop,
        (∀ A, S A → ∃ H, B A H) →
        (∀ A U H, S A → S U → equal A U → B A H → B U H) →
        (∀ A H (J : (X → X → Prop) → X → X → Prop), S A → B A H →
          (∀ T, equal (H T) (J T)) → B A J) →
        ∃ get : (X → X → Prop) → (X → X → Prop) → X → X → Prop,
          (∀ A, S A → B A (get A)) ∧
          ∀ A U, S A → S U → equal A U → ∀ T, equal (get A T) (get U T) := by
  intro equal indexed d hd
  refine rc_induct hd (fun i => ∀ j, SameRow Q i j → ∀ S, indexed j S →
    (∀ A U, S A → S U → equal A U ∨ ¬ equal A U) →
    ∀ B : (X → X → Prop) → ((X → X → Prop) → X → X → Prop) → Prop,
      (∀ A, S A → ∃ H, B A H) →
      (∀ A U H, S A → S U → equal A U → B A H → B U H) →
      (∀ A H (J : (X → X → Prop) → X → X → Prop), S A → B A H →
        (∀ T, equal (H T) (J T)) → B A J) →
      ∃ get : (X → X → Prop) → (X → X → Prop) → X → X → Prop,
        (∀ A, S A → B A (get A)) ∧
        ∀ A U, S A → S U → equal A U → ∀ T, equal (get A T) (get U T)) ?_ ?_ d am_refl
  · intro i io j ij S s _ B _ _ _
    refine ⟨fun _ T => T,?_,fun _ _ _ _ _ _ _ _ => Iff.rfl⟩
    intro A a
    obtain ⟨I,_,onto,faith⟩ := s
    obtain ⟨k,h⟩ := (onto A).mp a
    obtain ⟨hk,lt,_⟩ := faith k A h
    exact ((branch_bounds w k hk).1.2 (ro_lt_rows w lt am_refl (am_trans (am_rev ij) io))).elim
  intro i k hi prev step j kj S s test B total carry change
  have hj := branch_count_row w (rc_succ hi step) kj
  have member : ∃ A, S A := by
    obtain ⟨I,full,onto,_⟩ := s
    obtain ⟨A,a⟩ := full i hi (ro_lt_rows w (roc_next w step) am_refl kj)
    exact ⟨A,(onto A).mpr ⟨i,a⟩⟩
  obtain ⟨A,a⟩ := member
  obtain ⟨H,h⟩ := total A a
  obtain ⟨p,_,pj,small⟩ := branch_delete w j hj S s A a
  obtain ⟨get,hit,keep⟩ := prev p (rc_injective w step pj kj)
    (fun U => S U ∧ ¬ equal A U) small
    (fun U V u v => test U V u.1 v.1) B (fun U u => total U u.1)
    (fun U V J u v => carry U V J u.1 v.1) (fun U J K u => change U J K u.1)
  let gate := fun U T => branch_gate X (equal A U) (equal A U) (H T) (get U T) (H T) (get U T)
  let out := fun U T x y => (equal A U ∧ H T x y) ∨ (¬ equal A U ∧ get U T x y)
  refine ⟨out,?_,?_⟩
  · intro U u
    rcases test A U a u with yes|no
    · exact change U H (out U) u (carry A U H a u yes h)
        (fun T x y => ((gate U T).1 yes x y).symm)
    exact change U (get U) (out U) u (hit U ⟨u,no⟩)
      (fun T x y => ((gate U T).2.1 no x y).symm)
  intro U V u v eq T
  have same : equal A U ↔ equal A V :=
    ⟨fun h x y => (h x y).trans (eq x y),fun h x y => (h x y).trans (eq x y).symm⟩
  rcases test A U a u with yes|no
  · exact fun x y => ((gate U T).1 yes x y).trans ((gate V T).1 (same.mp yes) x y).symm
  exact (branch_gate X (equal A U) (equal A V) (H T) (get U T) (H T) (get V T)).2.2
    same (fun _ _ => Iff.rfl) (keep U V ⟨u,no⟩ ⟨v,fun h => no (same.mpr h)⟩ eq T)

#print axioms branch_span_select
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
