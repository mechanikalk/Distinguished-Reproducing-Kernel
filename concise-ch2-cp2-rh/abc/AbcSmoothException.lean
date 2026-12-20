import AbcSmoothNeighborBound
import AbcSmoothNine
import AbcSmoothFew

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

variable {F E N R : X}

/-- If at most two distinct prime images contain the product, every
    strict linear failure is 1 + 8 = 9, up to order and row agreement. -/
theorem abc_smooth_exception (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : am_mul Q e o d d F) (eight : am_mul Q e o d F E)
    (nine : am_mul Q e o t t N) (six : am_mul Q e o d t R)
    (point : AbcPoint Q e o a b c n r) (len : CountLength Q e o r j)
    (few : Within Q e o j d) (fail : Smaller Q e o r c) :
    SameRow Q r R ∧ SameRow Q c N ∧
      ((SameRow Q a e ∧ SameRow Q b E) ∨ (SameRow Q b e ∧ SameRow Q a E)) := by
  have impossible : ¬ Within Q e o c r := read_no_back w fail
  rcases abc_smooth_few w point two len few with ⟨_,_,cd,rd⟩|⟨p,hp,odd,dp,unit,pair⟩
  · exact (impossible ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr
      (am_trans cd (am_rev rd))⟩).elim
  obtain ⟨pt,cN⟩ := (abc_smooth_neighbor_bound w two three nine hp odd dp pair).resolve_left impossible
  have sum := point.2.2.2.2.2.1
  have E9 := an_swap w (abc_odd_start w two three four eight nine)
  refine ⟨am_congr w dp six am_refl pt,cN,?_⟩
  rcases unit with ae|be
  · exact .inl ⟨ae,rc_injective w ((ag_rows w am_refl ae am_refl).mp (an_swap w sum)) E9 cN⟩
  exact .inr ⟨be,rc_injective w ((ag_rows w am_refl be am_refl).mp sum) E9 cN⟩

/-- Retain the coefficient explicitly to compare the whole family
    at each k with the one exceptional pair. -/
def AbcSmoothFewBound (Q : X → X → Prop) (e o d k h : X) : Prop :=
  ∀ a b c n r j, AbcPoint Q e o a b c n r → CountLength Q e o r j →
    Within Q e o j d → AbcEstimate Q e o c r k h

theorem abc_smooth_few_iff (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : am_mul Q e o d d F) (eight : am_mul Q e o d F E)
    (nine : am_mul Q e o t t N) (six : am_mul Q e o d t R)
    (hh : rc_count Q e o h) (nh : ¬ SameRow Q h o) :
    AbcSmoothFewBound Q e o d k h ↔ AbcEstimate Q e o N R k h := by
  constructor
  · intro all
    obtain ⟨n,hit,len,_⟩ := abc_smooth_nine w two three four eight nine six
    exact all e E N n R d hit len (abc_within_self w d)
  intro bound a b c n r j point len few
  obtain ⟨hc,_,_,_,hr,nr,_⟩ := abc_positive w point
  rcases abc_order w hc hr with cr|fail
  · rintro x y z ⟨ck,⟨l,kl,rl⟩,hy⟩
    obtain ⟨u,rk,hu,_⟩ := abc_power w hr nr (rpow_count ck)
    have ny := abc_power_live w hr nr rl
    have uy := divisor_within w hu ny ⟨r,hr,aq_comm w ((rpow_step w rk kl).mp rl) (cd_axis w hu)⟩
    have hy' := abc_power_count w hr rl
    have yz := divisor_within w hy' (aq_live w hy nh ny) ⟨h,hh,aq_comm w hy (cd_axis w hy')⟩
    exact within_trans w (abc_power_mono w hc hr cr ck rk) (within_trans w uy yz)
  obtain ⟨rR,cN,_⟩ := abc_smooth_exception w two three four eight nine six point len few fail
  exact abc_estimate_rows w (am_rev cN) (am_rev rR) bound

/-- Two copies of six cover nine. The multiplier 2^k thus works
    for all ordered triples supported on at most two primes. -/
theorem abc_smooth_uniform (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : am_mul Q e o d d F) (eight : am_mul Q e o d F E)
    (nine : am_mul Q e o t t N) (six : am_mul Q e o d t R)
    (dk : rpow_at Q e o d k h) : AbcSmoothFewBound Q e o d k h := by
  have hd := rc_succ (count_one w) two
  have nd := roc_live w (count_one w) two
  have ht := rc_succ hd three
  have nt := roc_live w hd three
  have hR := count_mul w hd ht six
  have nR := aq_live w six nd nt
  have hH := abc_power_count w hd dk
  refine (abc_smooth_few_iff w two three four eight nine six hH (abc_power_live w hd nd dk)).mpr ?_
  obtain ⟨P,hP,dR⟩ := cd_mul w hd hR
  have tF := abc_occurrence_succ w (show Smaller Q e o d F from ⟨d,hd,nd,(ri_double w two).mp four⟩) three
  have Ft := am_compose w four six dR
  have NP := abc_mul_mono w ht ht tF (abc_within_self w t) nine Ft
  refine abc_estimate_lower w (count_mul w ht ht nine) hP NP ?_
  rintro x y z ⟨Pk,⟨l,kl,Rl⟩,hy⟩
  obtain ⟨u,Rk,_⟩ := abc_power w hR nR (rpow_count dk)
  have uy := abc_index_power w hR nR ⟨e,count_one w,kl⟩ Rk Rl
  exact abc_mul_mono w hH (abc_power_count w hR Rl) (abc_within_self w h) uy
    ((rpow_product w dR dk Rk).mp Pk) hy

#print axioms abc_smooth_exception
#print axioms AbcSmoothFewBound
#print axioms abc_smooth_few_iff
#print axioms abc_smooth_uniform
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
