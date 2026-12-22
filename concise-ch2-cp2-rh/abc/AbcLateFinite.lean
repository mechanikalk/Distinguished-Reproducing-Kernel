import AbcLateDecide

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}
variable {A B C E F H I J K L R S T U V W Y Z : X}

/-- Restrict the sequence to the initial degrees and to the
    very first index of each. -/
theorem abc_late_restrict (w : rw_marked Q e o f M D P)
    (seq : AbcLayerSequence Q e o d h Y a) (U : X) :
    AbcLatePass Q e o d h Y U a := by
  intro t _ _ r T i j l W A dr _ rr hi hj jl Ti YW aA
  exact seq t r T i j l l W A dr rr hi hj jl Ti (abc_within_self w l) YW aA

/-- For an odd candidate through Y, only the powers of two
    r < a² need to be tested. Every larger degree is supplied by
    the power of the candidate itself, even at equality. -/
theorem abc_late_finite (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hh : rc_count Q e o h)
    (hY : rc_count Q e o Y) (aa : am_mul Q e o a a U)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o) (odd : ¬ CountDvd Q e o d a)
    (aY : Within Q e o a Y) :
    AbcLayerSequence Q e o d h Y a ↔ AbcLatePass Q e o d h Y U a := by
  refine ⟨fun seq => abc_late_restrict w seq U,?_⟩
  intro pass t r T i j l H W A dr rr hi hj jl Ti Hl YW aA
  have pd := abc_leg_two_prime w two
  have hr := abc_power_count w pd.1 dr
  have nr := abc_power_live w pd.1 pd.2.1 dr
  have hT := count_add w hr hr rr
  have hi' := rc_succ hh hi
  have hH := count_mul w hT hi' Ti
  have nH := aq_live w Ti (abc_add_live w hr hr nr rr) (roc_live w hh hi)
  rcases abc_order w (count_mul w ha ha aa) hr with Ur|rU
  · obtain ⟨C,aC,hC,_⟩ := abc_power w ha na hT
    obtain ⟨x,first⟩ := abc_first_exists w hj hC
    have Tl := within_trans w (divisor_within w hT nH ⟨i,hi',Ti⟩) Hl
    have hit := abc_late_odd w two ha dr rr aa Ur hj jl Tl aC first ha na odd (abc_within_self w a) aA
    exact abc_late_cover w hj (abc_within_self w j) (abc_power_mono w ha hY aY aC YW) am_refl
      ((abc_layer_read w hj hC first (abc_power_count w ha aA) (abc_power_live w ha na aA)).mp hit)
  obtain ⟨k,hk,kH⟩ := (rc_cases hH).resolve_left nH
  have ht := rpow_count dr
  have tU := abc_smooth_above w ht (count_mul w ha ha aa) (abc_prime_power_high w pd ht dr) rU
  have kj := abc_first_narrow_cancel w (an_swap w kH) (an_swap w jl) Hl
  exact abc_late_cover w hj kj (abc_within_self w W) am_refl
    (pass t ht tU r T i k H W A dr rU rr hi hk kH Ti YW aA)

#print axioms abc_late_restrict
#print axioms abc_late_finite
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
