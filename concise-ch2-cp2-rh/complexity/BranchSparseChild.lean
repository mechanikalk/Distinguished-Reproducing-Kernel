import BranchSparseDefault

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

/-- Use the same orientation on the outbound crossing and
    on the selected terminal. Only the final table is supplied to
    the return rule, even when several marks are present. -/
theorem branch_sparse_child (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let orients := fun (lift : ((X → X → Prop) → X → X → Prop)) =>
      (∀ A, SameViews Q A → root A (lift A)) ∧
      ∀ A B, SameViews Q A → SameViews Q B → (equal (lift A) (lift B) ↔ equal A B)
    let stream := fun d R (lift : (X → X → Prop) → X → X → Prop)
        (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ lift A i j
    let sparse := fun d R (F : (X → X → Prop) → Prop) =>
      ∀ A B, level d R A → level d R B → F A → F B → equal A B
    let localCells := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, C F → ∀ i j, ∃ A, level d R A ∧
        ∀ G, C G → (F A ↔ G A) → (W F i j ↔ W G i j)
    let skip := fun A (F : (X → X → Prop) → Prop) U => F U ∧ ¬ equal A U
    let unpack := fun (T : X → X → Prop) => cross (paired T)
    let takes := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      localCells d R C W ∧ ∀ F, C F → named (W F)
    let reserve := fun (A T : X → X → Prop) i j => T i j ∨ blank T ∧ A i j
    let sendsChild := fun d m R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop)
        (get : (X → X → Prop) → X → X → Prop) =>
      ∀ F, C F → ∀ T, equal (unpack (W F)) T → level m R (get T) ∧
        (finds m R (avoids (forbid d R F)) → avoids (forbid d R F) (get T))
    let trimmed := fun d R lift A (F : (X → X → Prop) → Prop) => stream d R lift (skip A F)
    ∀ t n d m, IntrinsicSum Q e e t → rpow_at Q e o t n d → IntrinsicSum Q d d m →
      ∀ R, SameViews Q R → ∀ C, (∀ F, C F → binary d R F) →
        ∀ A, level d R A → (∀ F, C F → sparse d R (skip A F)) →
        ∀ lift, orients lift → takes d R C (trimmed d R lift A) ∧
          sendsChild d m R C (trimmed d R lift A) (fun T => lift (reserve A T)) := by
  intro equal move stage level stable binary finds opposite cross paired
  intro query target forbid avoids blank named root orients stream sparse
  intro localCells skip unpack takes reserve sendsChild trimmed
  intro t n d m two power dd R r C inputs A a one lift up
  have hd := (branch_power_cancel w two power).1
  have mask := branch_sparse_skip w ee d R A a
  have form := branch_sparse_form w ee back face sq miss turn t n d two power R r lift up
  have valid (F : (X → X → Prop) → Prop) (h : C F) := mask.1 F (inputs F h)
  refine ⟨⟨?_,fun F h => (form _ (valid F h)).1.mpr (one F h)⟩,?_⟩
  · have read := mask.2 _ (branch_sparse_cells w ee back face sq miss t n d two power R r lift up).2
    intro F h i j
    obtain ⟨B,b,law⟩ := read F (inputs F h) i j
    exact ⟨B,b,fun G g => law G (inputs G g)⟩
  intro F h T eq
  have via := ((form _ (valid F h)).2.1 (one F h)).1
  obtain ⟨b,win⟩ := branch_sparse_default w ee back face sq miss turn t n d two power R r A a
    F (inputs F h) (one F h) T (fun i j => (via i j).symm.trans (eq i j))
  have child := up.1 _ (branch_last Q e o d R _ b)
  have u := (branch_root_level w d m hd dd R _ _ child).mpr b
  have test := branch_exclusions w ee back face sq miss turn d m hd dd R r F (inputs F h)
  refine ⟨u,?_⟩
  intro yes
  exact (test.2.2.1 _ u).mpr (((inputs F h).1 _ _ child.2).mpr
    (win (test.2.2.2.2.mp yes)))

#print axioms branch_sparse_child
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
