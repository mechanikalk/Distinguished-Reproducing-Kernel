import BUlCommon
import BUlTest

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- The same equation, mask and actual divisor passes throughout.
    The sign tests constrain cancellation. They do not assume an
    implication from independence to fading or the converse. -/
def BUlResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BQtResult Q e o K L ∧
  ∀ A B, Whole Q e o A → Whole Q e o B →
    ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o →
    BUlTest Q e o A B h ∧
    (∀ U', BVOutside Q e o U' → BUlCommon Q e o A B h U') ∧
    (∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
      (∃ q, BUlWidth Q e o i q) ∧
      (∀ d y, rc_count Q e o d → ¬ SameRow Q d o → G d y → Smaller Q e o y o →
        BUlBand Q e o A B h i d) ∧
      ∀ q, BUlWidth Q e o i q →
        (∀ n, rc_count Q e o n → ¬ SameRow Q n o → BSpAvoid Q e o h n →
          ∃ m y, BUlRoot Q e o q n m ∧ G m y ∧ ¬ SameRow Q y o) ∧
        (∀ n i m j, BUlRoot Q e o q n m → BUlRoot Q e o q i j →
          SameRow Q m j → SameRow Q n i) ∧
        ∀ d t s x z m u, rc_count Q e o d → ¬ SameRow Q d o →
          am_mul Q e o h d t → IntrinsicSum Q t e s → rc_count Q e o x →
          am_mul Q e o s x z → rpow_at Q e o z q m →
          BOScan Q e o (BSmSize Q e o (BSpRough Q e o d G)) o m u → Within Q e o x u) ∧
    ∀ q i j C F x y, IntrinsicSum Q e e q → IntrinsicSum Q i e j →
      BVPick Q e o A B i C F → BUPoint Q e o A B x y → BUFree Q e o A B C x →
      ∃ R S l k, BCuCorners Q e o A B i C F R ∧
        BCuCorners Q e o A B j (BUSpan Q e o A B C x) (BVInsert Q F x y) S ∧
        rpow_at Q e o q i l ∧ rpow_at Q e o q j k ∧
        ∀ G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
          BUlCommon Q e o A B h (BQtFace Q e o A B h j l k x C F G R S)

theorem bul_result (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BUlResult Q e o K L := by
  refine ⟨bqt_result w sol ee kc lc,?_⟩
  intro A B hA hB h mask nh
  refine ⟨bul_test w hA hB mask nh,fun _ => bul_common w hA hB mask nh,?_,?_⟩
  · intro i G path
    refine ⟨bul_width w i,fun _ _ => bul_band w hA hB mask nh path,?_⟩
    intro q width
    have hh := ((bu_mask w hA hB).2 h mask).1
    have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
    have one := bk_unit w (bu_start am_refl am_refl) path
    have fac := bsp_factor w hA hB hh path
    obtain ⟨hq,_,slots⟩ := bul_layer w hA hB mask path width
    exact ⟨fun _ => bul_image w data one fac hq slots,fun _ _ _ _ => bul_unique w,
      fun _ _ _ _ _ _ _ => bul_pack w data one fac hq slots hh nh⟩
  intro q i j C F x y two ij pick pt free
  exact bul_face w hA hB mask nh (bqt_pair w hA hB mask nh two ij pick pt free)

/-- The locked input. Record the result only after constructing it. -/
theorem bul_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BUlResult Q e o K L ∧ hs_member K L (BUlResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bul_result w sol ee kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BUlResult
#print axioms bul_result
#print axioms bul_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
