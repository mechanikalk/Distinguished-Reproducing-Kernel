import BranchRateUpper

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

/-- Read one oriented child of each parent. Copying a parent's bit
    to both children and then reading the oriented child restores
    every original answer. Each direction uses a single parent per test. -/
theorem branch_rate_half (w : rw_marked Q e o f M D P) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let localAt := fun d R (B : (((X → X → Prop) → Prop) → Prop)) A =>
      ∀ F G, binary d R F → binary d R G → (F A ↔ G A) → (B F ↔ B G)
    let parentTests := fun d R b (g : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
      (∀ F, binary d R F → binary b Q (g F)) ∧
      ∀ T, level b Q T → ∃ A, level d R A ∧ localAt d R (fun F => g F T) A
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let orients := fun (lift : ((X → X → Prop) → X → X → Prop)) =>
      (∀ A, SameViews Q A → root A (lift A)) ∧
      ∀ A B, SameViews Q A → SameViews Q B → (equal (lift A) (lift B) ↔ equal A B)
    let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → (F U ↔ G U)
    ∀ lift, orients lift → ∀ b d, rc_count Q e o b → IntrinsicSum Q b b d →
      ∃ g h, parentTests d Q b g ∧ parentTests b Q d h ∧
        ∀ F, binary b Q F → sameOn b Q (g (h F)) F := by
  intro equal move stage level stable binary localAt parentTests root orients sameOn
  intro lift up b d hb twice
  let g := fun (F : (X → X → Prop) → Prop) T => level b Q T ∧ F (lift T)
  let h := fun (F : (X → X → Prop) → Prop) U => F (ReadThrough Q U U)
  have live := branch_last Q e o b Q
  have child (T : X → X → Prop) (t : level b Q T) : level d Q (lift T) :=
    (branch_root_level w b d hb twice Q (lift T) T (up.1 T (live T t))).mpr t
  have parent (U : X → X → Prop) (u : level d Q U) : level b Q (ReadThrough Q U U) :=
    ((branch_project w b d hb twice Q U).mp u).2
  refine ⟨g,h,⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · intro F f
    have carry : ∀ T U, equal T U → g F T → g F U := by
      rintro T U eq ⟨t,hit⟩
      have u := branch_change Q e o b Q T U t eq
      have same := (up.2 T U (live T t) (live U u)).mpr eq
      exact ⟨u,(f.1 _ _ same).mp hit⟩
    refine ⟨fun T U eq => ⟨carry T U eq,carry U T (fun i j => (eq i j).symm)⟩,?_⟩
    intro T t
    rcases f.2 _ (child T t) with yes|no
    · exact .inl ⟨t,yes⟩
    exact .inr (fun p => no p.2)
  · intro T t
    exact ⟨lift T,child T t,fun _ _ _ _ same =>
      ⟨fun p => ⟨t,same.mp p.2⟩,fun p => ⟨t,same.mpr p.2⟩⟩⟩
  · intro F f
    exact ⟨fun U V eq => f.1 _ _ (branch_product_congr (Q:=Q) eq eq),
      fun U u => f.2 _ (parent U u)⟩
  · intro U u
    exact ⟨ReadThrough Q U U,parent U u,fun _ _ _ _ same => same⟩
  intro F f T t
  have same := f.1 _ _ (up.1 T (live T t)).2
  exact ⟨fun p => same.mp p.2,fun hit => ⟨t,same.mpr hit⟩⟩

#print axioms branch_rate_half
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
