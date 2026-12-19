import BranchAdditive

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

/-- Close the literal leaf values under addition at each genuine split.
    Only a value matching the terminal entry test can be generated. -/
theorem branch_fold_sound (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let occurs := fun d R i j => ∃ U, level d R U ∧ U i j
    let weight := fun d R i j b =>
      (occurs d R i j ∧ SameRow Q b e) ∨ (¬ occurs d R i j ∧ SameRow Q b o)
    let fold := fun d R i j c =>
      ∀ H : X → (X → X → Prop) → X → Prop,
        (∀ k A b, SameRow Q k e → SameViews Q A →
          ((A i j ∧ SameRow Q b e) ∨ (¬ A i j ∧ SameRow Q b o)) → H k A b) →
        (∀ k l A S T a b z, IntrinsicSum Q k k l → SameViews Q A →
          root A S → root A T → ¬ equal S T →
          H k S a → H k T b → IntrinsicSum Q a b z → H l A z) →
        H d R c
    ∀ d R i j c, fold d R i j c → rc_count Q e o d ∧ weight d R i j c := by
  intro equal move stage level root occurs weight fold d R i j c tree
  refine tree (fun k A b => rc_count Q e o k ∧ weight k A i j b) ?_ ?_
  · intro k A b ke r leaf
    have he : rc_count Q e o e :=
      rc_succ (rc_null am_refl) (((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1)
    have bottom := branch_bottom w ee k ke A r i j
    refine ⟨branch_count_row w he (am_rev ke),?_⟩
    rcases leaf with ⟨yes,be⟩|⟨no,bo⟩
    · exact .inl ⟨bottom.mpr yes,be⟩
    exact .inr ⟨fun h => no (bottom.mp h),bo⟩
  intro k l A S T a b z add r s h diff left right sum
  have step := branch_additive w ee A S T r s h diff k l left.1 add i j
  exact ⟨branch_add w left.1 left.1 add,(step.2.2 a b left.2 right.2 z).mpr sum⟩

/-- Conversely the test always gives a value generated from the leaf
    entries by the split rule alone. Its row is unique at every depth. -/
theorem branch_fold (w : rw_marked Q e o f M D P) (ee : Q e e)
    (supply : ∀ x, Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ i, Contact.A Q e i →
        (S x i ↔ ReadThrough Q T (ReadThrough Q S T) e i)) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let occurs := fun d R i j => ∃ U, level d R U ∧ U i j
    let weight := fun d R i j b =>
      (occurs d R i j ∧ SameRow Q b e) ∨ (¬ occurs d R i j ∧ SameRow Q b o)
    let fold := fun d R i j c =>
      ∀ H : X → (X → X → Prop) → X → Prop,
        (∀ k A b, SameRow Q k e → SameViews Q A →
          ((A i j ∧ SameRow Q b e) ∨ (¬ A i j ∧ SameRow Q b o)) → H k A b) →
        (∀ k l A S T a b z, IntrinsicSum Q k k l → SameViews Q A →
          root A S → root A T → ¬ equal S T →
          H k S a → H k T b → IntrinsicSum Q a b z → H l A z) →
        H d R c
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R → ∀ i j,
        (∀ c, fold d R i j c ↔ weight d R i j c) ∧
        ∃ b, fold d R i j b ∧ rc_count Q e o b ∧ ro_less Q e o b t ∧
          ∀ c, fold d R i j c ↔ SameRow Q b c := by
  intro equal move stage level root occurs weight fold t n d two power
  have build : ∀ R, SameViews Q R → ∀ i j c, weight d R i j c → fold d R i j c := by
    refine rpow_induct power (fun _ k => ∀ A, SameViews Q A →
      ∀ i j c, weight k A i j c → fold k A i j c) ?_ ?_
    · intro _ k _ ke A r i j c answer H leaf _
      have bottom := branch_bottom w ee k ke A r i j
      apply leaf k A c ke r
      rcases answer with ⟨yes,ce⟩|⟨no,co⟩
      · exact .inl ⟨bottom.mp yes,ce⟩
      exact .inr ⟨fun hit => no (bottom.mpr hit),co⟩
    intro _ _ k l prior ih _ prod A r i j c answer H leaf step
    have kk := ad_right w (an_group w) two am_one_left am_one_left prod
    have hk := (branch_power_cancel w two prior).1
    obtain ⟨S,T,s,h,diff,_⟩ := branch_subtree w ee supply A r
    obtain ⟨a,wa,_⟩ := branch_weight w ee t two k hk S s.1 i j
    obtain ⟨b,wb,_⟩ := branch_weight w ee t two k hk T h.1 i j
    have add := branch_additive w ee A S T r s h diff k l hk kk i j
    exact step k l A S T a b c kk r s h diff (ih S s.1 i j a wa H leaf step)
      (ih T h.1 i j b wb H leaf step) ((add.2.2 a b wa wb c).mp answer)
  intro R r i j
  have test (c : X) : fold d R i j c ↔ weight d R i j c :=
    ⟨fun tree => (branch_fold_sound w ee d R i j c tree).2,build R r i j c⟩
  obtain ⟨b,ans,hb,lt,only⟩ := branch_weight w ee t two d (branch_power_cancel w two power).1 R r i j
  exact ⟨test,b,(test b).mpr ans,hb,lt,fun c => (test c).trans (only c)⟩

#print axioms branch_fold_sound
#print axioms branch_fold
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
