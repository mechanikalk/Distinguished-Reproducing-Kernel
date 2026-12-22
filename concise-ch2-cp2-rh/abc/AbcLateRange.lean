import AbcLateOdd
import AbcLateProduct
import AbcLateUpper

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

/-- Test all prime powers in B including the full multiplicity. -/
def AbcLateRange (Q : X → X → Prop) (e o Y B : X) : Prop :=
  ∀ p s a, CountPrime Q e o p → rpow_at Q e o p s a →
    CountDvd Q e o a B → Within Q e o a Y

/-- At any one degree r > Y², a passing prime power a = p^s
    satisfies a^(2r) ≤ p Y^(2r) ≤ a Y^(2r) for s > 0.
    Cancellation gives a ≤ Y independently of the size of p. -/
theorem abc_late_range (w : rw_marked Q e o f M D P)
    (hY : rc_count Q e o Y) (nY : ¬ SameRow Q Y o)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o) (rr : IntrinsicSum Q r r T)
    (YY : am_mul Q e o Y Y U) (Ur : Smaller Q e o U r)
    (YW : rpow_at Q e o Y T W) (BZ : rpow_at Q e o B r Z) (read : AbcLayerRead Q e o j W Z) :
    AbcLateRange Q e o Y B := by
  intro p s a hp pa ab
  have ha := abc_power_count w hp.1 pa
  have na := abc_power_live w hp.1 hp.2.1 pa
  rcases hs_row_cases w s o with so|ns
  · have ae := (rpow_zero_iff w (cd_axis w hp.1) so).mp pa
    obtain ⟨g,hg,gY⟩ := (rc_cases hY).resolve_left nY
    exact ⟨g,hg,an_swap w ((ag_rows w am_refl (am_rev ae) am_refl).mp gY)⟩
  have hW := abc_power_count w hY YW
  obtain ⟨A,aT,_⟩ := abc_power w ha na (rpow_count YW)
  obtain ⟨L,_,pW⟩ := cd_mul w hp.1 hW
  obtain ⟨M',_,aW⟩ := cd_mul w ha hW
  have pLe := divisor_within w hp.1 na (abc_fold_divides w hp.1 ns pa)
  have AL := abc_layer_single w hp pa ns nr rr aT BZ ab read hW pW
  exact abc_late_upper w ha na hY nY hr rr YY Ur aT YW aW
    (within_trans w AL (abc_mul_mono w hp.1 hW pLe (abc_within_self w W) pW aW))

/-- All large degrees give the same test on odd B. No restriction
    on the number of primes or on their multiplicities enters. -/
theorem abc_late_iff (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hY : rc_count Q e o Y) (nY : ¬ SameRow Q Y o)
    (hB : rc_count Q e o B) (nB : ¬ SameRow Q B o) (odd : ¬ CountDvd Q e o d B)
    (dr : rpow_at Q e o d t r) (rr : IntrinsicSum Q r r T)
    (YY : am_mul Q e o Y Y U) (Ur : Smaller Q e o U r)
    (hj : rc_count Q e o j) (jl : IntrinsicSum Q j e l) (Tl : Within Q e o T l)
    (YW : rpow_at Q e o Y T W) (BZ : rpow_at Q e o B r Z) (first : AbcFirstInput Q e o j W x) :
    CountDvd Q e o Z x ↔ AbcLateRange Q e o Y B := by
  have pd := abc_leg_two_prime w two
  have toRead := abc_layer_read w hj (abc_power_count w hY YW) first
    (abc_power_count w hB BZ) (abc_power_live w hB nB BZ)
  constructor
  · exact fun hit => abc_late_range w hY nY (abc_power_count w pd.1 dr)
      (abc_power_live w pd.1 pd.2.1 dr) rr YY Ur YW BZ (toRead.mp hit)
  intro range
  obtain ⟨g,hg,_,ug⟩ := Ur
  apply abc_late_product w hB nB first.1 first.2.1 BZ
  intro p s a u hp pa ab au
  exact abc_late_odd w two hY dr rr YY ⟨g,hg,ug⟩ hj jl Tl YW first
    (abc_power_count w hp.1 pa) (abc_power_live w hp.1 hp.2.1 pa)
    (fun da => odd (cd_trans w da ab)) (range p s a hp pa ab) au

#print axioms AbcLateRange
#print axioms abc_late_range
#print axioms abc_late_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
