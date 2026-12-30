import OPNonaGrowthHalf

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

/-- Remove the three exponents reserved for the multiplier p³.
    For r + 3 = k and L = k+1, the strict inequality 12 < L gives
    2L < 3r by comparing the two readings of 3L. -/
theorem op_nona_growth_length {F L : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (gg : am_mul Q e o F F g) (hk : rc_count Q e o k) (ke : IntrinsicSum Q k e L)
    (jj : IntrinsicSum Q j j L) (big : Within Q e o g j) (ll : IntrinsicSum Q L L x) :
    ∃ r b, rc_count Q e o r ∧ IntrinsicSum Q r t k ∧ am_mul Q e o t r b ∧
      Smaller Q e o x b := by
  have plus := (an_group w).reversible.toProbeSum.total
  have one := count_one w
  have hd := rc_succ one two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have hF := rc_succ hl five
  have hL := rc_succ hk ke
  have nF := roc_live w hl five
  have fg := divisor_within w hF (aq_live w gg nF nF)
    (show CountDvd Q e o F g from ⟨F,hF,gg⟩)
  obtain ⟨q,hq,gq⟩ := id big
  have hj := count_add w (count_mul w hF hF gg) hq gq
  have nj : ¬ SameRow Q j o := fun jo =>
    roc_live w hk ke (am_trans (am_rev ((rc_add_zero w jo).mp jj)) jo)
  have lf : Within Q e o l F := ⟨e,one,five⟩
  obtain ⟨r,hr,lr⟩ := within_trans w lf (within_trans w fg (within_trans w big ⟨j,hj,jj⟩))
  obtain ⟨s,rt⟩ := plus r t
  have sk := rc_injective w (bezout_translate w four rt (an_swap w lr)) ke am_refl
  obtain ⟨b,hb,tr⟩ := cd_mul w ht hr
  refine ⟨r,b,hr,(ag_rows w am_refl am_refl sk).mp rt,tr,?_⟩
  obtain ⟨u,hu,tl⟩ := cd_mul w ht hl
  obtain ⟨v,_,tv⟩ := cd_mul w ht hL
  have tf : Within Q e o t F := ⟨d,hd,az_rotate w four two five⟩
  have uj := within_trans w (op_mul_limits w hF hl tf lf tl gg) big
  have ul := op_limit_strict w hu hL uj (show Smaller Q e o j L from ⟨j,hj,nj,jj⟩)
  have ub := ag_distrib w lr tl tr tv
  have xl := ad_right w (an_group w) three ((ri_double w two).mpr ll) am_one_left tv
  obtain ⟨m,xu⟩ := plus x u
  exact (op_bound w hb (count_add w hL hL ll)).resolve_left fun bx =>
    read_no_back w ul ((op_shift w xl xu).mp ((op_shift w ub (an_swap w xu)).mpr bx))

#print axioms op_nona_growth_length
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
