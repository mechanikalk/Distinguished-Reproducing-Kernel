import BranchSparseReturn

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

/-- Even a free choice of probe and both coordinates identifies
    at most one parent. If the target is eligible, its contacts give
    the input. Otherwise the blank table does. No selection on the
    markings is needed in either case. -/
theorem branch_sparse_probe (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ i j, Q i j ↔ Links L i j)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e) :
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
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let orients := fun (lift : ((X → X → Prop) → X → X → Prop)) =>
      (∀ A, SameViews Q A → root A (lift A)) ∧
      ∀ A B, SameViews Q A → SameViews Q B → (equal (lift A) (lift B) ↔ equal A B)
    let stream := fun d R (lift : (X → X → Prop) → X → X → Prop)
        (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ lift A i j
    let square := fun U => ReadThrough Q U U
    let unpack := fun (T : X → X → Prop) => cross (paired T)
    let contact := fun (U V : X → X → Prop) => ∃ i j, U i j ∧ V i j
    let appears := fun d R (F : (X → X → Prop) → Prop) T =>
      named T ∧ ∀ A, level d R A → (F A ↔ contact A T)
    let oneSource := fun d R F => binary d R F ∧ ∃ T, appears d R F T
    let literalAt := fun m R (F : (X → X → Prop) → Prop) S i j =>
      ∀ U, level m R U → (F (square U) ↔ query S i j U)
    ∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
      ∀ R, SameViews Q R → ∀ lift, orients lift → ∀ F, binary d R F →
        ∀ S, SameViews Q S → ∀ i j, literalAt m R F S i j →
          oneSource d R F ∧
          (∀ A, level d R A → (F A ↔ equal (target S i j) A)) ∧
          (finds d R F ↔ level d R (target S i j)) ∧
          (level d R (target S i j) →
            equal (stream d R lift F) (lift (target S i j)) ∧
            equal (unpack (stream d R lift F)) (target S i j)) ∧
          (¬ level d R (target S i j) → blank (unpack (stream d R lift F))) := by
  intro equal move stage level stable binary finds opposite cross paired
  intro query target blank named root orients stream square unpack contact
  intro appears oneSource literalAt
  intro d m hd dd R r lift up F f S s i j lit
  let T := target S i j
  have read := branch_query w ee back face sq miss S s i j
  have eligible := (branch_query_test w ee back face sq miss d hd R S r s i j).1
  have law (A : X → X → Prop) (a : level d R A) : F A ↔ equal T A := by
    have child := up.1 A (branch_last Q e o d R A a)
    have u := (branch_root_level w d m hd dd R _ _ child).mpr a
    refine (f.1 _ _ child.2).symm.trans ((lit _ u).trans ((read.2.2 _ child.1).trans ?_))
    exact ⟨fun eq l k => (eq l k).trans (child.2 l k),
      fun eq l k => (eq l k).trans (child.2 l k).symm⟩
  have answer : finds d R F ↔ level d R T := by
    refine ⟨?_,fun a => ⟨T,a,(law T a).mpr (fun _ _ => Iff.rfl)⟩⟩
    rintro ⟨A,a,x⟩
    have eq := (law A a).mp x
    exact branch_change Q e o d R A T a (fun u v => (eq u v).symm)
  have via := branch_sparse_read w ee back face sq miss d R lift up F
  refine ⟨⟨f,?_⟩,law,answer,?_,?_⟩
  · rcases eligible with a|no
    · have v := branch_last Q e o d R T a
      obtain ⟨⟨k,hit⟩,pin⟩ := branch_identify w ee v
      refine ⟨T,.inl v,?_⟩
      intro A b
      refine (law A b).trans ⟨fun eq => ⟨e,k,(eq e k).mp hit,hit⟩,?_⟩
      rintro ⟨x,y,h,z⟩
      exact (pin x y z A (branch_last Q e o d R A b)).mp h
    refine ⟨fun _ _ => ¬ Q e e,.inr (fun _ _ h => h ee),?_⟩
    intro A a
    refine ⟨fun h => (no (answer.mp ⟨A,a,h⟩)).elim,?_⟩
    rintro ⟨_,_,_,h⟩
    exact (h ee).elim
  · intro a
    refine via.1 T a ((law T a).mpr (fun _ _ => Iff.rfl)) ?_
    intro A B v z x y l k
    exact ((law A v).mp x l k).symm.trans ((law B z).mp y l k)
  intro no k l hit
  obtain ⟨_,A,a,x,_⟩ := (via.2 k l).mp hit
  exact no (answer.mp ⟨A,a,x⟩)

#print axioms branch_sparse_probe
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
