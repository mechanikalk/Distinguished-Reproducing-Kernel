import BGrPrimes
import BGrGlobal
import BGrRough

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- The cost K is paid once for an entire row of coefficients. -/
def BGrLinear (Q : X → X → Prop) (e o K : X) (G : X → X → Prop) : Prop :=
  ∀ n x y, rc_count Q e o n → ¬ SameRow Q n o → G n x →
    am_mul Q e o K n y → Box Q e o x y

/-- One advance supplies both bounds for every divisor depth.
    No new mask is used to obtain the first bound. -/
theorem bgr_marked (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (more : BUAdvance Q e o A B l)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    (∃ k, rc_count Q e o k ∧ ¬ SameRow Q k o ∧ BGrLinear Q e o k G) ∧
    ∃ t, rc_count Q e o t ∧ ¬ SameRow Q t o ∧ ∀ n x, rc_count Q e o n →
      ¬ SameRow Q n o → BSpAvoid Q e o t n → G n x → Box Q e o x n := by
  have hh := ((bu_mask w hA hB).2 h mask).1
  have src := bu_data w (bu_law w hA hB hh)
  have data := (bo_layer w src path).2
  have one := bk_unit w (bu_start am_refl am_refl) path
  have fac := bsp_factor w hA hB hh path
  have outer := bgr_primes w hA hB mask nh (bk_marks w more) path
  obtain ⟨c,hc,nc,localBox⟩ := bgr_local w hA hB hh path
  exact ⟨bgr_global w data one fac hc nc localBox outer,
    bgr_rough w data one fac outer⟩

/-- The empty chain requires separate control of the unmodified input. -/
theorem bgr_linear (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (free : BUIndependent Q e o A B i) :
    ∃ k, rc_count Q e o k ∧ ¬ SameRow Q k o ∧ BGrLinear Q e o k G := by
  have hh := ((bu_mask w hA hB).2 h mask).1
  have src := bu_data w (bu_law w hA hB hh)
  rcases rc_cases (bo_layer w src path).1 with io|⟨l,hl,li⟩
  · have same := (bo_layers w src src (bo_begin am_refl) path (am_rev io)).mpr
      (fun n _ _ hn nn => src.2.2 n n _ _ hn nn am_refl)
    refine ⟨e,count_one w,am_one_live w,?_⟩
    intro n x y hn nn nx en
    obtain ⟨z,nz⟩ := src.1 n hn nn
    have ny := am_congr w am_one_left en am_refl am_refl
    exact be_extent w ⟨o,rc_null am_refl,(ag_rows w am_refl am_refl ny).mp
      ((rc_add_zero w am_refl).mpr am_refl)⟩
      (bo_box w (same n z x hn nn nz nx) (bgr_initial w hA hB hh hn nn nz))
  exact (bgr_marked w hA hB mask nh ((bu_advance w hl li).mp free) path).1

#print axioms BGrLinear
#print axioms bgr_marked
#print axioms bgr_linear
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
