import BranchRepeatNegative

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

/-- All local preparations of one named table face the same
    lower bound. Singletons must stay distinct up to the return, then
    lie together in a single power fiber. -/
theorem branch_repeat_necessary (w : rw_marked Q e o f M D P) (ee : Q e e) :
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
    let sparse := fun d R (F : (X → X → Prop) → Prop) =>
      ∀ A B, level d R A → level d R B → F A → F B → equal A B
    let basic := fun d R (C : ((X → X → Prop) → Prop) → Prop) =>
      C off ∧ ∀ A, level d R A → C (point A)
    let localCells := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, C F → ∀ i j, ∃ A, level d R A ∧
        ∀ G, C G → (F A ↔ G A) → (W F i j ↔ W G i j)
    let takes := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      localCells d R C W ∧ ∀ F, C F → named (W F)
    let separatesPoints := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ A B, level d R A → level d R B → equal (W (point A)) (W (point B)) → equal A B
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
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R → ∀ C W, basic d R C → (∀ F, C F → binary d R F) →
        takes d R C W → ∀ h J, cycles h J → ∀ i j, passAt d R C W J i j →
          (∀ F, C F → sparse d R F) ∧ ¬ ro_less Q e o h n ∧
          (separatesPoints d R (fun F => J (W F)) → ¬ ro_less Q e o e d) := by
  intro equal move stage level stable binary finds blank named off
  intro point sparse basic localCells takes separatesPoints tie cycles passAt
  intro t n d two power R r C W base inputs allowed h J path i j verdict
  obtain ⟨hh,reduce⟩ := branch_repeat_normal w ee t two h J path
  obtain ⟨m,_,size,_⟩ := rpow_total w (an_sum_axis w am_unit am_unit two) hh
  obtain ⟨K,norm⟩ := reduce m size
  obtain ⟨sees,join⟩ := branch_repeat_positive w ee m K J norm d R C W base allowed i j verdict
  have sep := branch_repeat_points w ee d R C W base inputs allowed sees
  have single (A : X → X → Prop) (a : level d R A) : finds d R (point A) :=
    ⟨A,a,fun _ _ => Iff.rfl⟩
  have idx := branch_index_level w ee t n d two power R r
  have hd := (branch_power_cancel w two power).1
  refine ⟨branch_sparse_block w ee d R C W base inputs allowed.2 allowed.1 sees,?_,?_⟩
  · obtain ⟨I,full,onto,_⟩ := idx
    have nz := (branch_count w two power).2.1
    have od := (roc_gap w (rc_null am_refl) hd).mpr
      ⟨d,hd,nz,((an_group w).reversible.toProbeSum.zero (ra_origin w) d).1⟩
    obtain ⟨A,a⟩ := full o (rc_null am_refl) od
    have v := (onto A).mpr ⟨o,a⟩
    have c := base.2 A v
    obtain ⟨S,s,rule⟩ := branch_repeat_fiber w ee m K J norm _ (allowed.2 _ c) i j
      ((verdict _ c).mpr (single A v))
    refine branch_repeat_bound w ee t n d h m two power size R r W sep S s.1 ?_
    intro B b
    exact (rule _ (allowed.2 _ (base.2 B b))).1.mp ((verdict _ (base.2 B b)).mpr (single B b))
  intro separate
  refine (branch_sparse_index w d (level d R) hd idx).mp ?_
  intro A B a b
  exact separate A B a b (join _ _ (base.2 A a) (base.2 B b) (single A a) (single B b))

#print axioms branch_repeat_necessary
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
