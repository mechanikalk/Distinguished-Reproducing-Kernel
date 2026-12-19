import BranchFixedCoordinate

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

/-- Adding one parent to a definite support increases its index
    bound by at most one. All names of that parent enter together. -/
theorem branch_extend_support (w : rw_marked Q e o f M D P) (ee : Q e e) :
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
    ∀ d R A, level d R A → ∀ h j, rc_count Q e o h → IntrinsicSum Q h e j →
      ∀ H, binary d R H →
      ∀ k, rc_count Q e o k → ¬ ro_less Q e o h k → indexed k H →
        binary d R (fun U => H U ∨ equal A U) ∧
        ∃ l, rc_count Q e o l ∧ ¬ ro_less Q e o j l ∧ indexed l (fun U => H U ∨ equal A U) := by
  intro equal move stage level stable binary indexed d R A a h j hh hj H test k hk bound size
  have pin := branch_table_test w ee d R A a
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro U V uv
    have first := test.1 U V uv
    have second := pin.1 U V uv
    constructor
    · rintro (p|p)
      · exact .inl (first.mp p)
      exact .inr (second.mp p)
    rintro (p|p)
    · exact .inl (first.mpr p)
    exact .inr (second.mpr p)
  · intro U u
    rcases test.2 U u with p|p
    · exact .inl (.inl p)
    rcases pin.2 U u with q|q
    · exact .inl (.inr q)
    exact .inr (fun z => q (z.resolve_left p))
  rcases test.2 A a with yes|no
  · obtain ⟨I,full,onto,faith⟩ := size
    refine ⟨k,hk,fun lt => bound (ro_trans w (roc_next w hj) lt),I,full,?_,faith⟩
    intro U
    refine Iff.trans ?_ (onto U)
    constructor
    · rintro (p|p)
      · exact p
      exact (test.1 A U p).mp yes
    exact fun p => .inl p
  obtain ⟨l,kl⟩ := (an_group w).reversible.toProbeSum.total k e
  have fresh : ∀ U, H U → ¬ equal A U :=
    fun U u eq => no ((test.1 A U eq).mpr u)
  refine ⟨l,rc_succ hk kl,?_,branch_insert w k l hk kl H size A fresh⟩
  intro lt
  rcases branch_cut_successor w hk kl (rc_succ hh hj) lt with low|same
  · exact bound (ro_trans w (roc_next w hj) low)
  exact bound (ro_lt_rows w (roc_next w hj) am_refl same)

#print axioms branch_extend_support
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
