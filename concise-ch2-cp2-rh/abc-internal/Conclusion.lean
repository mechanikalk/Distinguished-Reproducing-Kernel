import Nine

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.InternalAbc
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop} {e o f : X}

/-- The immediate images and the iterated unit gap identify the same row.
    The multiplication and exponent readings exist before making any
    comparison. No bound on the multiplicities enters. -/
def AbcImages (Q : X → X → Prop) (e o : X) : Prop :=
  (∀ n, rc_count Q e o n → (¬ SameRow Q n o) →
    (∃ r, AbcRadical Q e o n r) ∧
    (∀ r, AbcRadical Q e o n r ↔ AbcIndicator Q e o n r) ∧
    ∀ r m s, AbcRadical Q e o n r → AbcRadical Q e o m s →
      SameRow Q n m → SameRow Q r s) ∧
  (∀ a, rc_count Q e o a → (¬ SameRow Q a o) → ∃ I, AbcImage Q e o a I) ∧
  (∀ a k, rc_count Q e o a → (¬ SameRow Q a o) → rc_count Q e o k →
    ∃ x, rpow_at Q e o a k x ∧ rc_count Q e o x ∧ (¬ SameRow Q x o) ∧
      ∀ y, rpow_at Q e o a k y → SameRow Q x y) ∧
  (∀ a b, rc_count Q e o a → rc_count Q e o b → (¬ SameRow Q a o) → (¬ SameRow Q b o) →
    CountCoprime Q e o a b → ∃ c n r, AbcPoint Q e o a b c n r) ∧
  ∀ a b c n r, AbcPoint Q e o a b c n r →
    (∀ x y d m s, AbcPoint Q e o x y d m s → SameRow Q a x → SameRow Q b y →
      SameRow Q c d ∧ SameRow Q n m ∧ SameRow Q r s) ∧
    (∀ k d, rc_count Q e o k → rc_count Q e o d → (¬ SameRow Q d o) →
      ∃ x y z, AbcReading Q e o c r k d x y z ∧ rc_count Q e o x ∧ rc_count Q e o y ∧
        rc_count Q e o z ∧ (¬ SameRow Q x o) ∧ (¬ SameRow Q y o) ∧ (¬ SameRow Q z o) ∧
        ∀ i j h, AbcReading Q e o c r k d i j h → SameRow Q x i ∧ SameRow Q y j ∧ SameRow Q z h) ∧
    (∀ s d, rc_count Q e o s → rc_count Q e o d → ∃ i j k, AbcGapProbe Q e o a b s d i j k) ∧
    ∀ A B C, AbcImage Q e o a A → AbcImage Q e o b B → AbcImage Q e o c C →
      AbcReaches Q e o a b A B C r ∧
      (∀ s, rc_count Q e o s → (AbcReaches Q e o a b A B C s ↔ CountDvd Q e o r s)) ∧
      (∀ s, rc_count Q e o s → (¬ SameRow Q s o) →
        ((AbcReaches Q e o a b A B C s ∧ ∀ t, rc_count Q e o t → (¬ SameRow Q t o) →
          AbcReaches Q e o a b A B C t → Within Q e o s t) ↔ SameRow Q s r)) ∧
      ∀ j, rc_count Q e o j → (AbcCap Q e o n j ↔
        ∀ s x, rc_count Q e o s → rpow_at Q e o s j x →
          (AbcReaches Q e o a b A B C s ↔ AbcAccept Q e o a b A B C x e))

theorem abc_images (w : rw_marked Q e o f M D P) : AbcImages Q e o := by
  refine ⟨fun _ hn nn => ⟨abc_radical_exists w hn nn,fun _ => abc_radical_iff w hn nn,
    fun _ _ _ => abc_radical_unique w⟩,fun _ => abc_image_exists w,fun _ _ => abc_power w,
    fun _ _ => abc_point_exists w,?_⟩
  intro a b c n r point
  refine ⟨fun _ _ _ _ _ => abc_point_unique w point,fun _ _ => abc_reading_exists w point,
    fun _ _ => abc_probe_total w point,?_⟩
  intro A B C ia ib ic
  obtain ⟨_,_,_,_,hr,_⟩ := abc_positive w point
  exact ⟨(abc_reaches_iff w point ia ib ic hr).mpr (cd_self w hr),
    fun _ => abc_reaches_iff w point ia ib ic,fun _ => abc_reaches_least w point ia ib ic,
    fun _ => abc_reaches_at w point ia ib ic⟩

/-- For each count, every permitted turn admits a paired motion.
    The motion can vary. Its output row is always the square plus the unit.
    Every cutoff has a witness. The last two equivalences leave uniform existence open. -/
def AbcResult (Q : X → X → Prop) (e o : X) : Prop :=
  AbcImages Q e o ∧ (∃ i, Turn Q e o i) ∧
  (∀ x, rc_count Q e o x → ∃ a, rc_count Q e o a ∧ am_mul Q e o x x a) ∧
  (∀ i x a, Turn Q e o i → rc_count Q e o x → am_mul Q e o x x a →
    (∃ n, AbcColumnMotion Q e i x n) ∧
    ∀ p, AbcColumnMotion Q e i x p ↔ IntrinsicSum Q a e p) ∧
  (∀ k c, AbcEarlyHeight Q e o k c ↔
    ∃ a b n r l x y, AbcPoint Q e o a b c n r ∧ IntrinsicSum Q k e l ∧
      rpow_at Q e o c k x ∧ rpow_at Q e o r l y ∧ Smaller Q e o y x) ∧
  (∃ d t h j c, IntrinsicSum Q e e d ∧ IntrinsicSum Q d e t ∧ am_mul Q e o d d h ∧
    IntrinsicSum Q h e j ∧ am_mul Q e o t t c ∧ AbcEarlyHeight Q e o j c) ∧
  (∀ T : X → Prop,
    (∀ h, rc_count Q e o h →
      AbcColumnUnit Q e o (fun c => T c ∧ Within Q e o c h)) ∧
    ((∃ v, AbcCommonColumn Q e o T v) ↔ AbcColumnUnit Q e o T) ∧
    ((∃ v, AbcCommonColumn Q e o T v) ↔ ∃ h, rc_count Q e o h ∧ ∀ v,
      AbcCommonColumn Q e o (fun c => T c ∧ Within Q e o c h) v → AbcCommonColumn Q e o T v)) ∧
  (AbcUniform Q e o ↔ AbcCommonTest Q e o) ∧
  (AbcUniform Q e o ↔ ∀ k, rc_count Q e o k → (¬ SameRow Q k o) →
    AbcColumnUnit Q e o (AbcEarlyHeight Q e o k))

theorem abc_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      AbcResult Q e o ∧ hs_member K L (AbcResult Q e o) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,f,M,D,P,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have result : AbcResult Q e o :=
    ⟨abc_images w,turn_exists w,fun _ hx => cd_mul w hx hx,
      fun _ _ _ => abc_column_motion w,
      fun _ _ => abc_common_height w,abc_column_seed w,
      fun T => ⟨fun _ => abc_column_prefix w T,abc_column_unit w T,abc_common_column_stable w T⟩,
      abc_common_test w,abc_column_identify w⟩
  exact ⟨o,_,_,ra_origin w,sol,result,(hs_member_rule sol _).mp result⟩

/-- The existing closed solution supplies an example of the input via
    recovery. All arithmetic here is supplied by the general theorem. -/
theorem abc_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop),
      Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧
        AbcResult Q e o ∧ hs_member K L (AbcResult Q e o) := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,orig,s,laws,recorded⟩ := (abc_return (polar_recover sol ee)).2 e ee
  exact ⟨X,Q,e,o,K,L,ee,orig,s,laws,recorded⟩

#print axioms AbcImages
#print axioms abc_images
#print axioms AbcResult
#print axioms abc_return
#print axioms abc_model

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.InternalAbc
