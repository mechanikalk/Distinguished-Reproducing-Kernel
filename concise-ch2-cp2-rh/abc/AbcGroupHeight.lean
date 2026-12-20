import AbcGroupBound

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

/-- For *every* grouping the first product divides the power of the
    second. The proof uses only the two simultaneous product steps. -/
theorem abc_groups_power (w : rw_marked Q e o f M D P)
    (g : AbcGroups Q e o l n s) :
    rc_count Q e o l ∧ rc_count Q e o s ∧ (¬ SameRow Q s o) ∧
      ∀ u, rpow_at Q e o s l u → CountDvd Q e o n u := by
  refine g (fun j a b => rc_count Q e o j ∧ rc_count Q e o b ∧ (¬ SameRow Q b o) ∧
    ∀ v, rpow_at Q e o b j v → CountDvd Q e o a v) ?_ ?_
  · intro j a b jo ae be
    have hb := count_move w (count_one w) (am_rev be)
    refine ⟨rc_null jo,hb,fun bo => am_one_live w (am_trans (am_rev be) bo),?_⟩
    intro v bv
    exact cd_move w (cd_self w (count_one w)) (am_rev ae)
      (am_rev ((rpow_zero_iff w (cd_axis w hb) jo).mp bv))
  rintro j k a b c d i u ⟨hj,hb,nb,prev⟩ jk hi ni iu ua ib
  refine ⟨rc_succ hj jk,count_mul w hi hb ib,aq_live w ib ni nb,?_⟩
  intro v dv
  obtain ⟨p,bp,_,_,_⟩ := abc_power w hb nb hj
  obtain ⟨q,bq,_,_,_⟩ := abc_power w hb nb (rc_succ hj jk)
  have aq := cd_trans w (prev p bp) ⟨b,hb,aq_comm w ((rpow_step w bp jk).mp bq) (rpow_axis w bp)⟩
  exact abc_dvd_product w (cd_self w (abc_power_count w hi iu)) aq ua
    ((rpow_product w ib iu bq).mp dv)

/-- For a positive sum every count strictly above ab is at least c. -/
theorem abc_ab_next (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (na : ¬ SameRow Q a o) (nb : ¬ SameRow Q b o)
    (add : IntrinsicSum Q a b c) (ab : am_mul Q e o a b x)
    (xy : Within Q e o x y) (yz : Smaller Q e o y z)
    (hz : rc_count Q e o z) : Within Q e o c z := by
  refine (abc_order w (count_add w ha hb add) hz).resolve_right ?_
  rintro ⟨g,hg,ng,zg⟩
  obtain ⟨u,v,h,t,hu,hv,_,_,he,uv,ht⟩ := abc_predecessor_product w ha hb na nb add ab
  obtain ⟨d,hd,dg⟩ := (rc_cases hg).resolve_left ng
  obtain ⟨l,zd⟩ := (an_group w).reversible.toProbeSum.total z d
  have lh := rc_injective w ((rc_add_step w dg zd).mp zg) he am_refl
  have zh : Within Q e o z h := ⟨d,hd,(ag_rows w am_refl am_refl lh).mp zd⟩
  have hx : Within Q e o h x := ⟨t,count_mul w hu hv uv,ht⟩
  exact read_no_back w yz (within_trans w zh (within_trans w hx xy))

/-- If t ≤ k and m is positive, then k t^m ≤ t k^m. Compare the
    preceding powers and multiply both by tk. -/
theorem abc_mix_mono (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (hk : rc_count Q e o k) (le : Within Q e o t k)
    (nm : ¬ SameRow Q m o) (ts : am_mul Q e o t k s)
    (tu : rpow_at Q e o t m u) (kv : rpow_at Q e o k m v)
    (ku : am_mul Q e o k u x) (tv : am_mul Q e o t v y) : Within Q e o x y := by
  obtain ⟨j,hj,jm⟩ := (rc_cases (rpow_count tu)).resolve_left nm
  obtain ⟨p,_,tp,_⟩ := rpow_total w (cd_axis w ht) hj
  obtain ⟨q,_,kq,_⟩ := rpow_total w (cd_axis w hk) hj
  have sx := am_compose w (aq_comm w ts (cd_axis w hk)) ((rpow_step w tp jm).mp tu) ku
  have sy := am_compose w ts ((rpow_step w kq jm).mp kv) tv
  exact abc_mul_mono w (count_mul w ht hk ts) (abc_power_count w hk kq)
    (abc_within_self w s) (abc_power_mono w ht hk le tp kq) sx sy

/-- In a positive sum the two products for a and b combine to t.
    If k is larger than t then t^L < k t^(L-1). This strict step
    absorbs the possible gap of one between ab and c. -/
theorem abc_group_square (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (na : ¬ SameRow Q a o) (nb : ¬ SameRow Q b o)
    (add : IntrinsicSum Q a b c) (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (ml : IntrinsicSum Q m e l) (g : AbcFactorTriple Q e o l a b c s)
    (cc : am_mul Q e o c c x) (sy : rpow_at Q e o s l y) : Within Q e o x y := by
  obtain ⟨i,j,k,t,gi,gj,gk,ij,tk⟩ := g
  obtain ⟨hl,hi,ni,divi⟩ := abc_groups_power w gi
  obtain ⟨_,hj,nj,divj⟩ := abc_groups_power w gj
  obtain ⟨_,hk,nk,divk⟩ := abc_groups_power w gk
  have ht := count_mul w hi hj ij
  have nt := aq_live w ij ni nj
  have hc := count_add w ha hb add
  obtain ⟨p,ip,_,_,_⟩ := abc_power w hi ni hl
  obtain ⟨q,jq,_,_,_⟩ := abc_power w hj nj hl
  obtain ⟨u,tu,hu,nu,_⟩ := abc_power w ht nt hl
  obtain ⟨v,kv,hv,nv,_⟩ := abc_power w hk nk hl
  obtain ⟨d,hd,ab⟩ := cd_mul w ha hb
  have du := divisor_within w hd nu
    (abc_dvd_product w (divi p ip) (divj q jq) ab ((rpow_product w ij ip jq).mp tu))
  have cv := divisor_within w hc nv (divk v kv)
  have uv := (rpow_product w tk tu kv).mp sy
  rcases abc_order w hk ht with kt|lt
  · have cu := within_trans w cv (abc_power_mono w hk ht kt kv tu)
    exact abc_mul_mono w hc hv cu cv cc uv
  obtain ⟨A,tA,hA,nA,_⟩ := abc_power w ht nt hm
  obtain ⟨B,kB,hB,_,_⟩ := abc_power w hk nk hm
  obtain ⟨C,hC,kC⟩ := cd_mul w hk hA
  obtain ⟨E,hE,tE⟩ := cd_mul w ht hB
  have tU := (rpow_step w tA ml).mp tu
  have kV := (rpow_step w kB ml).mp kv
  have Au := aq_comm w tU (cd_axis w hA)
  have Ak := aq_comm w kC (cd_axis w hA)
  have uC := (abc_dilate w ht hk hA nA Au Ak).mp lt
  have cC := abc_ab_next w ha hb na nb add ab du uC hC
  obtain ⟨r,hr,_,tr⟩ := lt
  have cE := within_trans w cC (abc_mix_mono w ht hk ⟨r,hr,tr⟩ nm tk tA kB kC tE)
  exact abc_mul_mono w hc hE cC cE cc (aq_quad w Au kV Ak tE uv)

/-- No grouping uses a smaller product of bases in divisibility order.
    The square estimate applies to all groupings and all positive sums.
    Its low-index consequence is stated for every choice of power names. -/
def AbcGroupEstimates (Q : X → X → Prop) (e o : X) : Prop :=
  (∀ l n s t, AbcBase Q e o l n s → AbcGroups Q e o l n t → CountDvd Q e o s t) ∧
  ∀ a b c m l s, rc_count Q e o a → rc_count Q e o b → (¬ SameRow Q a o) →
    (¬ SameRow Q b o) → IntrinsicSum Q a b c → rc_count Q e o m → (¬ SameRow Q m o) →
    IntrinsicSum Q m e l → AbcFactorTriple Q e o l a b c s →
    (∃ x y z, am_mul Q e o c c x ∧ rpow_at Q e o s l y ∧ rpow_at Q e o c m z) ∧
    ∀ x y, am_mul Q e o c c x → rpow_at Q e o s l y →
      Within Q e o x y ∧ ∀ d z, IntrinsicSum Q e e d → Within Q e o m d →
        rpow_at Q e o c m z → ¬ Smaller Q e o y z

theorem abc_group_estimates (w : rw_marked Q e o f M D P) : AbcGroupEstimates Q e o := by
  constructor
  · intro l n s t base gt
    obtain ⟨hl,ht,nt,div⟩ := abc_groups_power w gt
    obtain ⟨p,tp,_⟩ := abc_power w ht nt hl
    exact (base.2 t p ht tp).mp (div p tp)
  intro a b c m l s ha hb na nb add hm nm ml g
  have hc := count_add w ha hb add
  have nc := fun co => na (ro_proper w (roc_nonnegative w ha) (roc_nonnegative w hb)
    ((ag_rows w am_refl am_refl co).mp add)).1
  constructor
  · obtain ⟨i,j,k,t,gi,gj,gk,ij,tk⟩ := g
    have hi := (abc_groups_power w gi).2.1
    have hj := (abc_groups_power w gj).2.1
    have hk := (abc_groups_power w gk).2.1
    have hs := count_mul w (count_mul w hi hj ij) hk tk
    obtain ⟨x,_,cc⟩ := cd_mul w hc hc
    obtain ⟨y,_,sy,_⟩ := rpow_total w (cd_axis w hs) (rc_succ hm ml)
    obtain ⟨z,cz,_⟩ := abc_power w hc nc hm
    exact ⟨x,y,z,cc,sy,cz⟩
  intro x y cc sy
  have xy := abc_group_square w ha hb na nb add hm nm ml g cc sy
  refine ⟨xy,?_⟩
  rintro d z two ⟨j,hj,mj⟩ cz yz
  obtain ⟨p,cp,hp,_⟩ := abc_power w hc nc hj
  have ce := rpow_one w (cd_axis w hc)
  have cx := rpow_add w ce ce two cc
  have zx := divisor_within w (abc_power_count w hc cz) (aq_live w cc nc nc)
    (show CountDvd Q e o z x from ⟨p,hp,(rpow_add_iff w cz cp mj).mp cx⟩)
  exact read_no_back w yz (within_trans w zx xy)

#print axioms abc_groups_power
#print axioms abc_ab_next
#print axioms abc_mix_mono
#print axioms abc_group_square
#print axioms AbcGroupEstimates
#print axioms abc_group_estimates
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
