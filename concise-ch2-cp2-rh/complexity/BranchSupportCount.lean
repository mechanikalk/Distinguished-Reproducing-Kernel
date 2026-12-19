import BranchMarkReturn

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

/-- Any definite support of a witness rule must contain at least
    the predecessor count. Distinguishing rejection alone already
    requires every parent, by comparison with the singletons. -/
theorem branch_support_count (w : rw_marked Q e o f M D P) (ee : Q e e) :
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
    let supports := fun d R (H : (X → X → Prop) → Prop) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G →
        (∀ U, level d R U → H U → (F U ↔ G U)) → equal (W F) (W G)
    let off := fun _ : X → X → Prop => ¬ Q e e
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let selects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∃ get : (X → X → Prop) → X → X → Prop,
        ∀ F, binary d R F → ∀ T, equal (W F) T →
          level d R (get T) ∧ (finds d R F → F (get T))
    let separates := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → equal (W off) (W F) → ¬ finds d R F
    ∀ t n d p, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      rc_count Q e o p → IntrinsicSum Q p e d →
      ∀ R, SameViews Q R → ∀ W H, binary d R H → supports d R H W →
        ∀ k, rc_count Q e o k → indexed k H →
          (selects d R W → ¬ ro_less Q e o k p) ∧ (separates d R W → ¬ ro_less Q e o k d) := by
  intro equal move stage level stable binary indexed supports off finds selects separates
  intro t n d p two power hp step R r W H test support k hk idx
  have zero : binary d R off := ⟨fun _ _ _ => Iff.rfl,fun _ _ => .inr (fun h => h ee)⟩
  have keep (F : (X → X → Prop) → Prop) (f : binary d R F)
      (none : ∀ U, level d R U → H U → ¬ F U) : equal (W off) (W F) :=
    support off F zero f (fun U u h => ⟨fun z => (z ee).elim,fun z => (none U u h z).elim⟩)
  constructor
  · intro pick
    exact (branch_certificate_depth w ee t n d p two power hp step R r W pick H test keep
      k k hk hk idx (fun lt => ro_strict w lt am_refl)).1
  intro sep
  have full (U : X → X → Prop) (u : level d R U) : H U := by
    refine (test.2 U u).resolve_right ?_
    intro no
    have one := branch_table_test w ee d R U u
    have same := keep (equal U) one (fun V _ v eq => no ((test.1 U V eq).mpr v))
    exact sep _ one same ⟨U,u,fun _ _ => Iff.rfl⟩
  exact branch_size_mono w d k (rc_succ hp step) hk _ H
    (branch_index_level w ee t n d two power R r) idx full

#print axioms branch_support_count
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
