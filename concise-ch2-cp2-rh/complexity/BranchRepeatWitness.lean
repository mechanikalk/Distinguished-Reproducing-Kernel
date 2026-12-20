import BranchRepeatSharp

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

/-- The input itself supplies the marked parent. After a single
    cell reports existence, a decoder for a marked parent is possible
    exactly when there is at most one eligible parent. -/
theorem branch_repeat_witness (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let named := fun T => SameViews Q T ∨ blank T
    let off := fun _ : X → X → Prop => ¬ Q e e
    let point := fun A => fun V => equal A V
    let basic := fun d R (C : ((X → X → Prop) → Prop) → Prop) =>
      C off ∧ ∀ A, level d R A → C (point A)
    let localCells := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, C F → ∀ i j, ∃ A, level d R A ∧
        ∀ G, C G → (F A ↔ G A) → (W F i j ↔ W G i j)
    let contact := fun (U V : X → X → Prop) => ∃ i j, U i j ∧ V i j
    let appears := fun d R (F : (X → X → Prop) → Prop) T =>
      named T ∧ ∀ A, level d R A → (F A ↔ contact A T)
    let takes := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      localCells d R C W ∧ ∀ F, C F → named (W F)
    let oneSource := fun d R F => binary d R F ∧ ∃ T, appears d R F T
    let raw := fun d R (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ A i j
    let tie := fun S U => ReadThrough Q U (ReadThrough Q S U)
    let cycles := fun h (J : (X → X → Prop) → X → X → Prop) =>
      ∀ P : X → ((X → X → Prop) → X → X → Prop) → Prop,
        (∀ i, SameRow Q i o → P i (fun U => U)) →
        (∀ i A S, SameViews Q S → P i A → P i (fun U => ReadThrough Q S (A U))) →
        (∀ i j A S, rc_count Q e o i → IntrinsicSum Q i e j → SameViews Q S →
          P i A → P j (fun U => tie S (A U))) → P h J
    let passAt := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop)
        (J : (X → X → Prop) → X → X → Prop) i j =>
      ∀ F, C F → (J (W F) i j ↔ finds d R F)
    let getMarked := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∃ get : (X → X → Prop) → X → X → Prop,
        ∀ F, C F → finds d R F → ∀ T, equal (W F) T → level d R (get T) ∧ F (get T)
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R →
        getMarked d R (oneSource d R) (raw d R) ∧
        ∀ C W, basic d R C → (∀ F, C F → binary d R F) → takes d R C W →
          ∀ h J, cycles h J → ∀ i j, passAt d R C W J i j →
            (getMarked d R C (fun F => J (W F)) ↔ ¬ ro_less Q e o e d) := by
  intro equal move stage level stable binary finds blank named off
  intro point basic localCells contact appears takes oneSource raw tie cycles
  intro passAt getMarked
  intro t n d two power R r
  constructor
  · refine ⟨fun T => T,?_⟩
    rintro F f ⟨A,a,x⟩ T eq
    have law := branch_sparse_native w ee back face sq miss turn t n d two power R r F f.1
    have same := law.2.2.2 A a x (law.1.mpr f.2)
    have moveTo : equal A T := fun i j => (same i j).symm.trans (eq i j)
    exact ⟨branch_change Q e o d R A T a moveTo,(f.1.1 A T moveTo).mp x⟩
  intro C W base inputs allowed h J path i j verdict
  constructor
  · rintro ⟨get,use⟩
    have need := branch_repeat_necessary w ee t n d two power R r C W base inputs allowed h J path i j verdict
    refine need.2.2 ?_
    intro A B a b eq
    have ax := (use _ (base.2 A a) ⟨A,a,fun _ _ => Iff.rfl⟩ _ eq).2
    have bx := (use _ (base.2 B b) ⟨B,b,fun _ _ => Iff.rfl⟩ (J (W (point B)))
      (fun _ _ => Iff.rfl)).2
    exact fun x y => (ax x y).trans (bx x y).symm
  intro small
  have idx := branch_index_level w ee t n d two power R r
  have same := (branch_sparse_index w d (level d R) (branch_power_cancel w two power).1 idx).mpr small
  obtain ⟨_,_,_,_,A,a⟩ := branch_sparse_domain w ee back face sq miss turn t n d two power R r
  refine ⟨fun _ => A,?_⟩
  rintro F f ⟨B,b,x⟩ _ _
  exact ⟨a,((inputs F f).1 B A (same B A b a)).mp x⟩

#print axioms branch_repeat_witness
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
