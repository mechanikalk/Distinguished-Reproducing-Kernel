import BranchSparseInput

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

/-- For a family admitting the empty input and all individual
    marks, the exact criterion for a one-table verdict is one original
    query per input. To return a child one can omit a single fixed
    parent before applying the same criterion. -/
theorem branch_sparse_criteria (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let opposite := fun x y => ∃ a b c g,
      ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
      IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
    let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
    let paired := fun U => ReadThrough Q U (cross U)
    let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
    let target := fun S i j u v =>
      ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
    let forbid := fun d R (F : (X → X → Prop) → Prop) j =>
      level d R (target Q e j) ∧ ¬ F (target Q e j)
    let avoids := fun (B : X → Prop) U => ∀ j, B j → ¬ query Q e j U
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let off := fun _ : X → X → Prop => ¬ Q e e
    let point := fun A => fun V => equal A V
    let square := fun U => ReadThrough Q U U
    let basic := fun d R (C : ((X → X → Prop) → Prop) → Prop) =>
      C off ∧ ∀ A, level d R A → C (point A)
    let localCells := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, C F → ∀ i j, ∃ A, level d R A ∧
        ∀ G, C G → (F A ↔ G A) → (W F i j ↔ W G i j)
    let skip := fun A (F : (X → X → Prop) → Prop) U => F U ∧ ¬ equal A U
    let unpack := fun (T : X → X → Prop) => cross (paired T)
    let takes := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      localCells d R C W ∧ ∀ F, C F → named (W F)
    let saysYes := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F G, C F → C G → equal (unpack (W F)) (unpack (W G)) → (finds d R F ↔ finds d R G)
    let sendsChild := fun d m R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop)
        (get : (X → X → Prop) → X → X → Prop) =>
      ∀ F, C F → ∀ T, equal (unpack (W F)) T → level m R (get T) ∧
        (finds m R (avoids (forbid d R F)) → avoids (forbid d R F) (get T))
    let canDecide := fun d R C => ∃ W, takes d R C W ∧ saysYes d R C W
    let canPick := fun d m R C => ∃ W get, takes d R C W ∧ sendsChild d m R C W get
    let unitInput := fun m R (F : (X → X → Prop) → Prop) =>
      ∃ j, Contact.A Q e j ∧ ∀ U, level m R U → (F (square U) ↔ query Q e j U)
    let literalAt := fun m R (F : (X → X → Prop) → Prop) S i j =>
      ∀ U, level m R U → (F (square U) ↔ query S i j U)
    let oneProbe := fun m R F => ∃ S i j, SameViews Q S ∧ literalAt m R F S i j
    ∀ t n d m, IntrinsicSum Q e e t → rpow_at Q e o t n d → IntrinsicSum Q d d m →
      ∀ R, SameViews Q R → ∀ C, basic d R C → (∀ F, C F → binary d R F) →
        (canDecide d R C ↔ ∀ F, C F → unitInput m R F) ∧
        (canDecide d R C ↔ ∀ F, C F → oneProbe m R F) ∧
        (canPick d m R C ↔ ∃ A, level d R A ∧ ∀ F, C F → unitInput m R (skip A F)) := by
  intro equal move stage level stable binary finds opposite cross paired
  intro query target forbid avoids blank named off point square basic
  intro localCells skip unpack takes saysYes sendsChild canDecide canPick unitInput literalAt
  intro oneProbe
  intro t n d m two power dd R r C base inputs
  let sparse := fun d R (F : (X → X → Prop) → Prop) =>
    ∀ A B, level d R A → level d R B → F A → F B → equal A B
  have native := branch_sparse_native w ee back face sq miss turn t n d two power R r
  have literal := branch_sparse_literal w ee back face sq miss turn t n d m two power dd R r
  have check := (branch_sparse_decision w ee back face sq miss turn t n d two power R r
    C base inputs).1
  have choose := (branch_sparse_witness w ee back face sq miss turn t n d m two power dd R r
    C base inputs).1
  have axis (F : (X → X → Prop) → Prop) (f : binary d R F) :
      sparse d R F ↔ unitInput m R F := by
    have pair := (literal F f).2.1
    exact ⟨fun one => pair.mp ⟨f,(native F f).1.mp one⟩,
      fun h => (native F f).1.mpr (pair.mpr h).2⟩
  have under (A : X → X → Prop) (a : level d R A) (F : (X → X → Prop) → Prop) (g : C F) :=
    axis _ ((branch_sparse_skip w ee d R A a).1 F (inputs F g))
  have first : canDecide d R C ↔ ∀ F, C F → unitInput m R F :=
    check.trans ⟨fun h F g => (axis _ (inputs F g)).mp (h F g),
      fun h F g => (axis _ (inputs F g)).mpr (h F g)⟩
  have same (F : (X → X → Prop) → Prop) (g : C F) : unitInput m R F ↔ oneProbe m R F :=
    (literal F (inputs F g)).2.1.symm.trans (literal F (inputs F g)).2.2.1
  refine ⟨first,first.trans ⟨fun h F g => (same F g).mp (h F g),
    fun h F g => (same F g).mpr (h F g)⟩,choose.trans ⟨?_,?_⟩⟩
  · rintro ⟨A,a,one⟩
    exact ⟨A,a,fun F g => (under A a F g).mp (one F g)⟩
  rintro ⟨A,a,h⟩
  exact ⟨A,a,fun F g => (under A a F g).mpr (h F g)⟩

#print axioms branch_sparse_criteria
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
