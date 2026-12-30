import BYsModel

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
variable {F G : X → X → Prop} {A B h g U V R N : X}

/-- A new prime changes j(j+1) to (j+1)(j+2). The common
    multiplier j+1 stays on the cofactor. The saving on the
    prime power pays for the change because d(j+2) ≤ (d+1)j. -/
theorem byt_lift (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (ds : IntrinsicSum Q d e s)
    (dd : IntrinsicSum Q d d U) (hj : rc_count Q e o j) (uj : Within Q e o U j)
    (jk : IntrinsicSum Q j e k) (kl : IntrinsicSum Q k e l)
    (hn : rc_count Q e o n) (hx : Whole Q e o x)
    (mq : am_mul Q e o m q n) (ab : am_mul Q e o a b x)
    (sa : am_mul Q e o s a u) (jb : am_mul Q e o j b v)
    (dm : am_mul Q e o d m r) (left : Box Q e o u r) (right : Box Q e o v q)
    (lx : am_mul Q e o l x y) : Box Q e o y n := by
  have grp := an_group w
  have hs := rc_succ hd ds
  have hk := rc_succ hj jk
  have hl := rc_succ hk kl
  have dj := within_trans w (show Within Q e o d U from ⟨d,hd,dd⟩) uj
  have nj : ¬ SameRow Q j o := by
    obtain ⟨b,hb,db⟩ := dj
    intro jo
    exact nd (ro_proper w (roc_nonnegative w hd) (roc_nonnegative w hb)
      ((ag_rows w am_refl am_refl jo).mp db)).1
  obtain ⟨t,ht,sj⟩ := cd_mul w hs hj
  have nt := aq_live w sj (roc_live w hd ds) nj
  obtain ⟨_,_,jd⟩ := cd_mul w hj hd
  obtain ⟨_,_,kd⟩ := cd_mul w hk hd
  obtain ⟨_,_,ld⟩ := cd_mul w hl hd
  have low := az_rotate w (ad_right w grp jk jd am_one_left kd) dd
    (ad_right w grp kl kd am_one_left ld)
  have high := ad_right w grp ds (aq_comm w jd (cd_axis w hd)) am_one_left sj
  have room := bds_harmonic_add w (bo_inside w) uj low high
  refine bop_shrink w ht nt (count_one w) (am_one_live w) hl hn hd hx
    (am_one_right w (cd_axis w ht)) (am_one_right w (cd_axis w hl)) ld room ?_ lx
  intro i c tx nd'
  exact bq_box_mul w left right (aq_quad w sj ab sa jb tx)
    (am_compose w dm mq (aq_comm w nd' (cd_axis w hd)))

/-- For x distinct eligible prime divisors, both consecutive
    multipliers 2d+x and 2d+x+1 can be paid at the linear scale.
    The initial constant is (2d+1)(2d)c. -/
theorem byt_save_total (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (fac : BBFactors Q e o F)
    (hc : rc_count Q e o c) (linear : BGrLinear Q e o c F)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (ds : IntrinsicSum Q d e s)
    (dd : IntrinsicSum Q d d U) (ue : IntrinsicSum Q U e V)
    (vu : am_mul Q e o V U R) (rc : am_mul Q e o R c N)
    (ht : rc_count Q e o t)
    (save : ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p t →
      ∀ i m a u l, rpow_at Q e o p i m → ¬ SameRow Q i o →
        F m a → am_mul Q e o s a u → am_mul Q e o d m l → Box Q e o u l)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (read : BODiv Q e o (BPgUnit Q e o t) n x)
    (ux : IntrinsicSum Q U x k) (kl : IntrinsicSum Q k e l)
    (ny : F n y) (ky : am_mul Q e o k y z) (lz : am_mul Q e o l z u)
    (nb : am_mul Q e o N n b) : Box Q e o u b := by
  have hU := count_add w hd hd dd
  have hR := count_mul w (rc_succ hU ue) hU vu
  have hN := count_mul w hR hc rc
  refine row_count_descent w (fun n => ∀ x k l y z u b, ¬ SameRow Q n o →
    BODiv Q e o (BPgUnit Q e o t) n x → IntrinsicSum Q U x k → IntrinsicSum Q k e l →
    F n y → am_mul Q e o k y z → am_mul Q e o l z u → am_mul Q e o N n b →
    Box Q e o u b) ?_ hn x k l y z u b nn read ux kl ny ky lz nb
  intro n hn ih x k l y z u b nn read ux kl ny ky lz nb
  rcases bpf_save_prime w read with xo|⟨p,hp,pt,pn⟩
  · have uk := (rc_add_zero w xo).mp ux
    have vl := (an_group w).single ((ag_rows w uk am_refl am_refl).mp ue) kl
    obtain ⟨a,_,cn⟩ := cd_mul w hc hn
    exact bq_box_mul w (be_self w hR) (linear n y a hn nn ny cn)
      (am_compose w (am_move w vu vl uk am_refl) ky lz) (bhc_assoc w rc cn nb)
  obtain ⟨i,m,q,block⟩ := bx_block_exists w hn nn hp pn
  obtain ⟨hm,nm,_,_,_,_,_,qn⟩ := bx_block_info w block
  have hq := block.2.2.2.1
  have pq := block.2.2.2.2.1
  have nq := fun qo => pq (cd_zero w hp.1 qo)
  obtain ⟨g,prev⟩ := (bo_repeat_data w (bpg_unit w ht)).1 q hq nq
  have hg := bsz_div_scan (G:=BPgUnit Q e o t) w (bpg_pos w) prev
  have gx := (bpf_block w ht block prev read).1 pt
  obtain ⟨_,ni,pow,_,_,mq⟩ := block
  obtain ⟨j,ug⟩ := (an_group w).reversible.toProbeSum.total U g
  have hj := count_add w hU hg ug
  have jk := defect_assoc w ug gx ux
  have hk := rc_succ hj jk
  obtain ⟨a,ma⟩ := data.1 m hm nm
  obtain ⟨v,qv⟩ := data.1 q hq nq
  obtain ⟨r,sa,_⟩ := am_total w (cd_axis w (rc_succ hd ds)) a
  obtain ⟨i',_,dm⟩ := cd_mul w hd hm
  obtain ⟨b',_,nq'⟩ := cd_mul w hN hq
  obtain ⟨v',jv,_⟩ := am_total w (cd_axis w hj) v
  obtain ⟨v'',kv',_⟩ := am_total w (cd_axis w hk) v'
  obtain ⟨_,kv,_⟩ := am_total w (cd_axis w hk) v
  have prod := fac p i m q n a v y hp pow hq pq mq ma qv ny
  exact byt_lift w hd nd ds dd hj ⟨g,hg,ug⟩ jk kl (count_mul w hN hn nb)
    (whole_mul w (.inl hk) (data.2.1 n y hn nn ny) ky)
    (packet_commute w nq' mq nb) (packet_commute w kv prod ky)
    sa (packet_commute w kv jv kv') dm (save p hp pt i m a r i' pow ni ma sa dm)
    (ih q hq qn g j k v v' v'' b' nq prev ug jk qv jv kv' nq') lz

/-- The square of one plus the observed frequency times the magnitude
    is bounded by a fixed multiple of the index at every positive input. -/
theorem byt_saving (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    ∃ k t, rc_count Q e o k ∧ ¬ SameRow Q k o ∧ rc_count Q e o t ∧ ¬ SameRow Q t o ∧
      ∀ a x y j u v b, rc_count Q e o a → ¬ SameRow Q a o →
        BODiv Q e o (BPgUnit Q e o t) a x → BSmSize Q e o G a y →
        IntrinsicSum Q x e j → am_mul Q e o j y u → am_mul Q e o j u v →
        am_mul Q e o k a b → Within Q e o v b := by
  have hh := ((bu_mask w hA hB).2 h mask).1
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  obtain ⟨c,hc,nc,linear⟩ := bcv_linear w hA hB mask nh path
  obtain ⟨d,s,hd,nd,ds,t,ht,nt,save⟩ := bwn_shift_saving w hA hB mask nh path
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨U,dd⟩ := plus d d
  have hU := count_add w hd hd dd
  have nU := (ro_rise w (roc_nonnegative w hd) ⟨roc_nonnegative w hd,nd⟩ dd).2
  obtain ⟨V,ue⟩ := plus U e
  obtain ⟨R,hR,vu⟩ := cd_mul w (rc_succ hU ue) hU
  obtain ⟨k,hk,rc⟩ := cd_mul w hR hc
  refine ⟨k,t,hk,aq_live w rc (aq_live w vu (roc_live w hU ue) nU) nc,ht,nt,?_⟩
  intro a x y j u v b ha na read size xj jy ju ka
  have hx := bsz_div_scan (G:=BPgUnit Q e o t) w (bpg_pos w) read
  have hj := rc_succ hx xj
  obtain ⟨l,ux⟩ := plus U x
  obtain ⟨m,lm⟩ := plus l e
  have hl := count_add w hU hx ux
  have hm := rc_succ hl lm
  have jl := bds_harmonic_add w (be_pos w hU nU) (bo_inside w) (an_swap w xj) ux
  have jm := within_trans w jl (show Within Q e o l m from ⟨e,count_one w,lm⟩)
  obtain ⟨z,hz,ly⟩ := cd_mul w hl size.1
  obtain ⟨r,_,mz⟩ := cd_mul w hm hz
  have uz := bmo_mul w hj size.1 jl (bo_inside w) jy ly
  refine within_trans w (bmo_mul w hj hz jm uz ju mz) ?_
  obtain ⟨g,hg,ml⟩ := cd_mul w hm hl
  refine bk_upper w (bsm_charge w hg size (am_compose w ml ly mz) ?_)
  intro p q ap gp
  obtain ⟨_,lp,_⟩ := am_total w (cd_axis w hl) p
  exact byt_save_total w data (bsp_factor w hA hB hh path) hc linear
    hd nd ds dd ue vu rc ht save ha na read ux lm ap lp (bhc_assoc w ml lp gp) ka

#print axioms byt_lift
#print axioms byt_save_total
#print axioms byt_saving
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
