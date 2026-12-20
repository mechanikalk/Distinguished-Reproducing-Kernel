import AbcOccurrenceFourth

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d h i k l m n r t x y z : X}

/-- Since n ≤ cn ≤ c^4, the bound t^(4l) ≤ hn gives t^l ≤ hc.
    Raising c ≤ tr to l then gives c^l ≤ hc r^l. Cancelling the
    positive height leaves the estimate at its predecessor index. -/
theorem abc_occurrence_transfer (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r)
    (hk : rc_count Q e o k) (kl : IntrinsicSum Q k e l)
    (two : IntrinsicSum Q e e i) (four : IntrinsicSum Q i i d)
    (ld : am_mul Q e o l d m) (hH : rc_count Q e o h) (nH : ¬ SameRow Q h o)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (tm : rpow_at Q e o t m x) (hn' : am_mul Q e o h n y) (xy : Within Q e o x y)
    (tr : am_mul Q e o t r z) (cz : Within Q e o c z) : AbcEstimate Q e o c r k h := by
  obtain ⟨hc,nc,hn,nn,hr,_⟩ := abc_positive w point
  have hi := rc_succ (count_one w) two
  have hd := count_add w hi hi four
  have nd := abc_add_live w hi hi (roc_live w (count_one w) two) four
  obtain ⟨W,cd',hW,_⟩ := abc_power w hc nc hd
  obtain ⟨q,_,cn⟩ := cd_mul w hc hn
  have nq := divisor_within w hn (aq_live w cn nc nn) ⟨c,hc,aq_comm w cn (cd_axis w hn)⟩
  have nW := within_trans w nq (abc_occurrence_growth_gap w point two four cd' cn)
  obtain ⟨V,_,hW'⟩ := cd_mul w hH hW
  have yV := abc_mul_mono w hH hW (abc_within_self w h) nW hn' hW'
  obtain ⟨C,tl,hC,nC,_⟩ := abc_power w ht nt (rc_succ hk kl)
  obtain ⟨U,CU,_⟩ := abc_power w hC nC hd
  have Cx := rpow_move w CU am_refl am_refl
    (rpow_unique w (abc_power_iterate w tl CU ld) tm)
  obtain ⟨D',_,hC'⟩ := cd_mul w hH hc
  have CD := abc_occurrence_fourth w hC nC hc nc hH nH hd nd Cx cd' hW' hC'
    (within_trans w xy yV)
  rintro A B R ⟨ck,⟨j,kj,rj⟩,hB'⟩
  have rl := rpow_move w rj am_refl ((an_group w).single kj kl) am_refl
  have hA := abc_power_count w hc ck
  have hB := abc_power_count w hr rl
  have hR := count_mul w hH hB hB'
  obtain ⟨S,_,cA⟩ := cd_mul w hc hA
  obtain ⟨L,_,CB⟩ := cd_mul w hC hB
  obtain ⟨T,_,cR⟩ := cd_mul w hc hR
  have DB := am_compose w (aq_comm w hC' (cd_axis w hc)) hB' cR
  have SL := abc_power_mono w hc (count_mul w ht hr tr) cz (rpow_succ ck kl cA)
    ((rpow_product w tr tl rl).mpr CB)
  have LT := abc_mul_mono w hC hB CD (abc_within_self w B) CB DB
  exact (abc_order w hA hR).resolve_right fun RA =>
    read_no_back w ((abc_dilate w hR hA hc nc cR cA).mp RA) (within_trans w SL LT)

#print axioms abc_occurrence_transfer
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
