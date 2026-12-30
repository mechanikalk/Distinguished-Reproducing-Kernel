import BMcAt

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
variable {G : X → X → Prop} {A B h J : X}

/-- At the unit, descent at j = l compares the two scans after
    multiplying each by l. Cancel this positive count before squaring. -/
theorem bmc_base (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ii : am_mul Q e o i i J) (jd : IntrinsicSum Q J e d) (dl : IntrinsicSum Q d d l)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o) (div : CountDvd Q e o h s)
    (cut : ∀ p, CountPrime Q e o p → Within Q e o p l → CountDvd Q e o p s)
    (te : SameRow Q t e) (me : SameRow Q m e) : BMcAt Q e o G s t m := by
  intro x r n c u v z hx tx rr hc cover src dst vv X₀ Y₀ U V uu zz tX mY
  have rx := am_congr w tx am_one_left te am_refl
  have xx := am_move w rr rx rx am_refl
  have hi := (bo_layer w (bu_reading w hA hB mask).1 path).1
  have hJ := count_mul w hi hi ii
  have hd := rc_succ hJ jd
  have hl := count_add w hd hd dl
  have nl := (ro_rise w (roc_nonnegative w hd) ⟨roc_nonnegative w hd,roc_live w hJ jd⟩ dl).2
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨g,ll⟩ := plus l l
  obtain ⟨a,b,lu,gv,ab⟩ :=
    bmd_down w hA hB mask path ii jd dl hl (bo_inside w) hs ns div cut hx n c u v g
      xx hc cover src dst ll
  obtain ⟨p,two⟩ := plus e e
  have lz := bhc_assoc w (aq_comm w ((ri_double w two).mpr ll) (cd_axis w hl))
    ((ri_double w two).mpr vv) gv
  have hu := (biv_seen w src (fun _ _ _ _ _ => bnp_count w)).1
  have hv := (biv_seen w dst (fun _ _ _ _ _ => bnp_count w)).1
  have hz := count_add w hv hv vv
  have uz := be_order w hl nl hu hz lu lz ab
  exact be_mono w (count_one w) (be_both w hu hz uz uu zz)
    (am_move w tX te am_refl am_refl) (am_move w mY me am_refl am_refl)

/-- A repeated prime multiplies both weights by p. At the same x,
    the second scan extends from (t x)² to (p t x)² with nonnegative entries. -/
theorem bmc_repeat (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o)
    (ht : rc_count Q e o t) (_nt : ¬ SameRow Q t o) (hm : rc_count Q e o m)
    (hp : CountPrime Q e o p) (pt : am_mul Q e o p t a) (pm : am_mul Q e o p m b)
    (old : BMcAt Q e o G s t m) : BMcAt Q e o G s a b := by
  intro x i n l u v z hx ax ii hl cover src dst vv X₀ Y₀ U V uu zz aX bY
  obtain ⟨j,hj,tx⟩ := cd_mul w ht hx
  have pj := bhc_assoc w pt tx ax
  have hi := count_mul w hp.1 hj pj
  have ji := be_mono w hj (be_pos w hp.1 hp.2.1)
    (am_one_right w (cd_axis w hj)) (aq_comm w pj (cd_axis w hj))
  obtain ⟨k,hk,jj⟩ := cd_mul w hj hj
  have kn := be_both w hj hi ji jj ii
  have cov : BACovers Q e o k l := fun d hd nd dk => cover d hd nd (within_trans w dk kn)
  have out := bnp_part w (bsp_rough_data w (bmag_size_data w data) hs ns) hl
  obtain ⟨d,kd⟩ := bo_exists w out (rc_null am_refl) hk
  obtain ⟨hd,dv⟩ := bsz_flat_mono w out (fun _ _ _ _ => bnp_count w)
    hk (count_mul w hi hi ii) kn kd dst
  obtain ⟨r,dd⟩ := (an_group w).reversible.toProbeSum.total d d
  have prev := old x j k l u d r hx tx jj hl cov src kd dd
  have hr := count_add w hd hd dd
  have hv := (biv_seen w dst (fun _ _ _ _ _ => bnp_count w)).1
  have hz := count_add w hv hv vv
  have rz := bds_harmonic_add w dv dv dd vv
  obtain ⟨q,hq,rr⟩ := cd_mul w hr hr
  obtain ⟨T,tX,_⟩ := am_total w (cd_axis w ht) X₀
  obtain ⟨M₀,_,mq⟩ := cd_mul w hm hq
  obtain ⟨N,mY,_⟩ := am_total w (cd_axis w hm) Y₀
  have last := be_mono w hm (be_both w hr hz rz rr zz) mq mY
  exact be_mono w hp.1 (within_trans w (prev X₀ q T M₀ uu rr tX mq) last)
    (bhc_assoc w pt tX aX) (bhc_assoc w pm mY bY)

#print axioms bmc_base
#print axioms bmc_repeat
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
