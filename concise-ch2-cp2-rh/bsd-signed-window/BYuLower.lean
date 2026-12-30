import BYtModel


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

/-- For d = p^j the identity holds even when p divides n.
    F(p²dn) + p F(d) F(n) = F(pd) F(pn). -/
theorem byu_ladder (w : rw_marked Q e o f M D P)
    (law : BULaw Q e o (BULocal Q e o A B h))
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (pow : rpow_at Q e o p j d) :
    ∀ r s n m k u v x y t l c b, am_mul Q e o p d r → am_mul Q e o p r s →
      rc_count Q e o n → ¬ SameRow Q n o → am_mul Q e o p n m → am_mul Q e o s n k →
      BUCoeff Q e o A B h d u → BUCoeff Q e o A B h r v →
      BUCoeff Q e o A B h n x → BUCoeff Q e o A B h m y → BUCoeff Q e o A B h k t →
      am_mul Q e o p u l → am_mul Q e o l x c → am_mul Q e o v y b → IntrinsicSum Q t c b := by
  have data := bu_data w law
  have rp := cd_axis w hp.1
  obtain ⟨a,fp⟩ := data.1 p hp.1 hp.2.1
  refine rpow_induct pow (fun _ d => ∀ r s n m k u v x y t l c b, am_mul Q e o p d r → am_mul Q e o p r s →
      rc_count Q e o n → ¬ SameRow Q n o → am_mul Q e o p n m → am_mul Q e o s n k →
      BUCoeff Q e o A B h d u → BUCoeff Q e o A B h r v →
      BUCoeff Q e o A B h n x → BUCoeff Q e o A B h m y → BUCoeff Q e o A B h k t →
      am_mul Q e o p u l → am_mul Q e o l x c → am_mul Q e o v y b → IntrinsicSum Q t c b) ?_ ?_
  · intro _ d _ de r s n m k u v x y t l c b dr rs hn _ pn sk du rv nx my kt pu lx vy
    have eu := data.2.2 e d e u (count_one w) (am_one_live w) (am_rev de)
      (bu_start am_refl am_refl) du
    have pr := am_congr w (am_one_right w rp) dr am_refl (am_rev de)
    have av := data.2.2 p r a v hp.1 hp.2.1 pr fp rv
    have pl := am_congr w (am_one_right w rp) pu am_refl eu
    obtain ⟨z,pm,_⟩ := am_total w rp m
    have kz := am_assoc w (am_move w rs am_refl (am_rev pr) am_refl) pn sk pm
    obtain ⟨_,_,px,ay,eq⟩ := be_column_pair w law hp keep fp hn pn
      (am_move w pm am_refl am_refl (am_rev kz)) nx my kt
    exact (ag_rows w am_refl (am_congr w px lx pl am_refl) (am_congr w ay vy av am_refl)).mp eq
  intro j j' d r prev ih _ dr s g n m k v b x y t l c B' rs sg hn nn pn gk rv sb nx my kt pv lx by'
  obtain ⟨hd,nd⟩ := tally_input w ((multiplicity_power w hp prev p).1 am_refl)
  have hr := count_mul w hp.1 hd dr
  have nr := aq_live w dr hp.2.1 nd
  have hm := count_mul w hp.1 hn pn
  have nm := aq_live w pn hp.2.1 nn
  obtain ⟨q,hq,pm⟩ := cd_mul w hp.1 hm
  obtain ⟨z,qz⟩ := data.1 q hq (aq_live w pm hp.2.1 nm)
  obtain ⟨u,du⟩ := data.1 d hd nd
  obtain ⟨_,_,pu,av,bu⟩ := be_column_pair w law hp keep fp hd dr rs du rv sb
  obtain ⟨_,_,px,ay,zy⟩ := be_column_pair w law hp keep fp hn pn pm nx my qz
  have hv := data.2.1 r v hr nr rv
  obtain ⟨_,ly,_⟩ := am_total w (am_star_axis w (whole_real w
    (whole_mul w (.inl hp.1) (data.2.1 d u hd nd du) pu))) y
  obtain ⟨_,vz,_⟩ := am_total w (am_star_axis w (whole_real w hv)) z
  have sg' := aq_comm w sg (cd_axis w (count_mul w hp.1 hr rs))
  obtain ⟨_,sm',_⟩ := am_total w (cd_axis w (count_mul w hp.1 hr rs)) m
  have sm := am_move w sm' am_refl am_refl (am_rev (am_assoc w sg' pn gk sm'))
  exact bng_next w hv pv px ay zy av bu ly vz
    (ih _ _ _ _ _ _ _ _ _ _ _ _ _ dr rs hm nm pm sm du rv my qz kt pu ly vz) lx by'

/-- On a retained prime power r = p d the ladder through d reads
    F(r)² = F(r²) + p F(d)². Nonnegative readings through n² therefore
    force F(n)² ≥ n by multiplying the bounds on the full prime blocks. -/
theorem byu_square (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (keep : BSpAvoid Q e o h n)
    (nx : BUCoeff Q e o A B h n x) (xx : am_mul Q e o x x y) (nm : am_mul Q e o n n m)
    (positive : ∀ j z, rc_count Q e o j → ¬ SameRow Q j o → Within Q e o j m →
      BUCoeff Q e o A B h j z → rc_count Q e o z) : Within Q e o n y := by
  let F := BUCoeff Q e o A B h
  have law := bu_law w hA hB hh
  have data := bu_data w law
  have fac : BBFactors Q e o F := bsp_factor w hA hB hh
    (bo_begin (n := o) am_refl)
  have one : ∀ d u b, SameRow Q d e → F d u → am_mul Q e o u u b → Within Q e o d b := by
    intro d u b de du uu
    have eu := data.2.2 e d e u (count_one w) (am_one_live w) (am_rev de)
      (bu_start am_refl am_refl) du
    have eb := am_congr w am_one_left uu eu eu
    exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_trans de eb)⟩
  have prime : ∀ p k a, CountPrime Q e o p → ¬ CountDvd Q e o p h →
      rpow_at Q e o p k a → Within Q e o a n →
      ∀ v b, F a v → am_mul Q e o v v b → Within Q e o a b := by
    intro p k a hp ph pow
    refine rpow_induct pow (fun _ r => Within Q e o r n →
      ∀ v b, F r v → am_mul Q e o v v b → Within Q e o r b) ?_ ?_
    · exact fun _ d _ de _ u b => one d u b de
    intro j _ d r old ih _ pd rn v b rv vv
    have hd := bmo_count w hp.1 old
    have nd := bmo_live w hp.2.1 old
    have hr := count_mul w hp.1 hd pd
    have nr := aq_live w pd hp.2.1 nd
    have dn := within_trans w (divisor_within w hd nr
      ⟨p,hp.1,aq_comm w pd (cd_axis w hd)⟩) rn
    obtain ⟨u,du⟩ := data.1 d hd nd
    obtain ⟨z,uu,_⟩ := am_total w (am_star_axis w (whole_real w (data.2.1 d u hd nd du))) u
    obtain ⟨l,pu,_⟩ := am_total w (cd_axis w hp.1) u
    obtain ⟨c,pz,_⟩ := am_total w (cd_axis w hp.1) z
    obtain ⟨s,_,pr⟩ := cd_mul w hp.1 hr
    obtain ⟨t,ht,rr⟩ := cd_mul w hr hr
    obtain ⟨_,_,dr⟩ := cd_mul w hd hr
    have sd := am_compose w pr (aq_comm w dr (cd_axis w hr)) (bhc_assoc w pd dr rr)
    have nt := aq_live w rr nr nr
    obtain ⟨g,tg⟩ := data.1 t ht nt
    have hg := positive t g ht nt (be_both w hr hn rn rr nm) tg
    have add := byu_ladder w law hp ph old r s d r t u v u v g l c b
      pd pr hd nd pd sd du rv du rv tg pu (am_compose w pu uu pz) vv
    exact within_trans w (be_mono w hp.1 (ih dn u z du uu) pd pz) ⟨g,hg,an_swap w add⟩
  refine row_count_descent w (fun a => ¬ SameRow Q a o → BSpAvoid Q e o h a →
    Within Q e o a n → ∀ z t, F a z → am_mul Q e o z z t → Within Q e o a t)
    ?_ hn nn keep (bo_inside w) x y nx xx
  intro a ha ih na good an z t az zz
  rcases hs_row_cases w a e with ae|ae
  · exact one a z t ae az zz
  obtain ⟨p,hp,pa⟩ := count_prime_factor w ha na ae
  obtain ⟨k,d,j,block⟩ := bx_block_exists w ha na hp pa
  obtain ⟨hd,nd,_,_,_,_,_,drop⟩ := bx_block_info w block
  obtain ⟨_,_,pow,hj,pj,dj⟩ := block
  have nj := fun jo => pj (cd_zero w hp.1 jo)
  have ja : CountDvd Q e o j a := ⟨d,hd,aq_comm w dj (cd_axis w hj)⟩
  have jn := within_trans w (divisor_within w hj na ja) an
  have dn := within_trans w (divisor_within w hd na ⟨j,hj,dj⟩) an
  obtain ⟨u,du⟩ := data.1 d hd nd
  obtain ⟨v,jv⟩ := data.1 j hj nj
  have hu := data.2.1 d u hd nd du
  have hv := data.2.1 j v hj nj jv
  obtain ⟨b,uu,_⟩ := am_total w (am_star_axis w (whole_real w hu)) u
  obtain ⟨c,vv,_⟩ := am_total w (am_star_axis w (whole_real w hv)) v
  have db := prime p k d hp (good p hp pa) pow dn u b du uu
  have jc := ih j hj drop nj (fun q hq qj => good q hq (cd_trans w qj ja)) jn v c jv vv
  have uv := fac p k d j a u v z hp pow hj pj dj du jv az
  have bc := aq_quad w uv uv uu vv zz
  have hb := whole_square w hu uu
  obtain ⟨_,_,bj⟩ := cd_mul w hb hj
  exact within_trans w (be_mono w hj db (aq_comm w dj (cd_axis w hj))
    (aq_comm w bj (cd_axis w hj))) (be_mono w hb jc bj bc)

/-- For 1 ≤ i ≤ x the positions h(x+i)+1 are distinct, avoid h and
    lie strictly above l². If the original row has no negative entry
    through m², every one pays at least l to its first magnitude scan.
    The next n positions in the second scan each contain that prefix. -/
theorem byu_large (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (hh : rc_count Q e o h) (nh : ¬ SameRow Q h o)
    (hs : IntrinsicSum Q h e s)
    (hl : rc_count Q e o l) (hx : rc_count Q e o x)
    (ll : am_mul Q e o l l a) (ax : Within Q e o a x)
    (xx : IntrinsicSum Q x x b) (sb : am_mul Q e o s b n)
    (nn : IntrinsicSum Q n n m) (mm : am_mul Q e o m m t)
    (lx : am_mul Q e o l x c) (nc : am_mul Q e o n c d)
    (positive : ∀ j z, rc_count Q e o j → ¬ SameRow Q j o → Within Q e o j t →
      BUCoeff Q e o A B h j z → rc_count Q e o z)
    (first : BOScan Q e o (BSmSize Q e o (BUCoeff Q e o A B h)) o n u)
    (total : BOTotal Q e o (BSmSize Q e o (BUCoeff Q e o A B h)) m y) :
    Within Q e o c u ∧ Within Q e o d y := by
  have data := bu_data w (bu_law w hA hB hh)
  have hn := count_mul w (rc_succ hh hs) (count_add w hx hx xx) sb
  have hm := count_add w hn hn nn
  obtain ⟨_,ones⟩ := bo_exists w (ba_ones w) (rc_null am_refl) hx
  obtain ⟨_,la,scaled⟩ := bmd_slice_scan w hl (ba_fold_move w ones (ba_triangle_scan w ones))
  have src := ba_fold_move w scaled (am_congr w la lx am_refl am_refl)
  let R := fun i j => ∃ k r, IntrinsicSum Q x i k ∧ am_mul Q e o h k r ∧ IntrinsicSum Q r e j
  have bound : Within Q e o c u := by
    refine bmag_pack w (R := R) (bmd_slice_data w (ba_ones w) hl)
      (bmag_size_data w data) (fun _ _ _ _ hit => hit.1) src first ?_ ?_
    · rintro i z hi ni ix ⟨_,ve,lv⟩
      obtain ⟨k,xi⟩ := (an_group w).reversible.toProbeSum.total x i
      have hk := count_add w hx hi xi
      have kb := bds_harmonic_add w (bo_inside w) ix xi xx
      have ek := within_trans w (be_pos w hi ni) ⟨x,hx,an_swap w xi⟩
      obtain ⟨r,hr,hk'⟩ := cd_mul w hh hk
      obtain ⟨j,rj⟩ := (an_group w).reversible.toProbeSum.total r e
      have hj := rc_succ hr rj
      have nj := roc_live w hr rj
      have avoid : BSpAvoid Q e o h j := fun p hp pj ph => bp_odd_one w hp (bhc_signed
        (cd_diff w hp.1 (count_one w) (cd_trans w ph ⟨k,hk,hk'⟩) pj rj))
      obtain ⟨q,_,sk⟩ := cd_mul w (rc_succ hh hs) hk
      have kh := aq_comm w hk' (cd_axis w hk)
      have ke := am_one_right w (cd_axis w hk)
      have rk := ag_distrib w hs kh ke (aq_comm w sk (cd_axis w hk))
      have jn := within_trans w (bds_harmonic_add w (bo_inside w) ek rj rk)
        (be_mono w (rc_succ hh hs) kb sk sb)
      refine ⟨j,hj,nj,jn,⟨k,r,xi,hk',rj⟩,?_⟩
      rintro v ⟨hv,g,jg,sign⟩
      obtain ⟨f₁,_,vv⟩ := cd_mul w hv hv
      have gg : am_mul Q e o g g f₁ := by
        rcases sign with gv|vg
        · exact am_move w vv (am_rev gv) (am_rev gv) am_refl
        exact bs_neg_sq w vv vg
      obtain ⟨_,_,jj⟩ := cd_mul w hj hj
      have jm := within_trans w jn ⟨n,hn,nn⟩
      have jf := byu_square w hA hB hh hj nj avoid jg gg jj
        (fun _ _ hi' ni' le => positive _ _ hi' ni'
          (within_trans w le (be_both w hj hm jm jj mm)))
      have kr := be_mono w hk (be_pos w hh nh) ke kh
      have kf := within_trans w kr (within_trans w ⟨e,count_one w,rj⟩ jf)
      have af := bh_up w (bh_then w ax ⟨i,hi,ni,xi⟩) kf
      obtain ⟨p,hp,_,lp⟩ := bh_square_lt w hl hv ll vv af
      have zl := am_congr w lv (am_one_right w (cd_axis w hl)) am_refl ve
      exact ⟨p,hp,(ag_rows w (am_rev zl) am_refl am_refl).mp lp⟩
    rintro i j v z ⟨_,_,xi,ha,av⟩ ⟨_,_,xj,hb,bz⟩ vz
    exact (an_group w).cancel xi xj ((am_cancel w nh ha hb).mpr (rc_injective w av bz vz))
  obtain ⟨_,nu,_⟩ := am_total w (cd_axis w hn) u
  exact ⟨bound,within_trans w (be_mono w hn bound nc nu) (bul_mass w data hn first nn total nu)⟩

/-- On a nonnegative prefix every divisor pass contains its final entry.
    Earlier terms cannot decrease that entry. -/
theorem byu_last (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (pos : ∀ j x, rc_count Q e o j → ¬ SameRow Q j o → Within Q e o j n →
      F j x → rc_count Q e o x)
    (read : BODiv Q e o F n y) :
    ∃ v, F n v ∧ Within Q e o v y := by
  obtain ⟨a,u,_,prev,step,hit⟩ := (bo_cases read).resolve_left (fun z => nn z.1)
  obtain ⟨_,v,nv,uv⟩ := hit.resolve_right (fun no => no.1 (cd_self w hn))
  have hu : rc_count Q e o u := by
    refine prev (fun b y => Within Q e o b n → rc_count Q e o y)
      (fun _ _ _ yo _ => rc_null yo) ?_ ⟨e,count_one w,step⟩
    rintro b c y z hb ih bc move le
    have hy := ih (within_trans w ⟨e,count_one w,bc⟩ le)
    rcases move with ⟨_,r,cr,yr⟩|⟨_,yz⟩
    · exact count_add w hy (pos c r (rc_succ hb bc) (roc_live w hb bc) le cr) yr
    exact count_move w hy yz
  exact ⟨v,nv,u,hu,an_swap w uv⟩

/-- The magnitude of the initial reading is dominated on this whole
    prefix, with the endpoint fixed before the number of passes. -/
theorem byu_prefix (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (pos : ∀ j x, rc_count Q e o j → ¬ SameRow Q j o → Within Q e o j m →
      F j x → rc_count Q e o x)
    (path : BORepeat Q e o F i G) :
    ∀ j x z, rc_count Q e o j → ¬ SameRow Q j o → Within Q e o j m →
      BSmSize Q e o F j x → G j z → Within Q e o x z := by
  have src := bmag_size_data w data
  refine path (fun _ H => ∀ j x z, rc_count Q e o j → ¬ SameRow Q j o →
    Within Q e o j m → BSmSize Q e o F j x → H j z → Within Q e o x z) ?_ ?_
  · intro _ _ j x z hj nj jm jx jz
    have xz := src.2.2 j j x z hj nj am_refl jx ⟨pos j z hj nj jm jz,z,jz,.inl am_refl⟩
    exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr xz⟩
  intro _ _ H ih _ j x z hj nj jm jx jz
  have nonneg : ∀ k y, rc_count Q e o k → ¬ SameRow Q k o → Within Q e o k j →
      H k y → rc_count Q e o y := by
    intro k y hk nk kj ky
    obtain ⟨u,ku⟩ := src.1 k hk nk
    obtain ⟨r,hr,ur⟩ := ih k u y hk nk (within_trans w kj jm) ku ky
    exact count_add w ku.1 hr ur
  obtain ⟨v,jv,vz⟩ := byu_last w hj nj nonneg jz
  exact within_trans w (ih j x v hj nj jm jx jv) vz

/-- A finite sign check through the square of the endpoint forces a
    lower bound on the signed total simultaneously at all depths. -/
theorem byu_lower (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o)
    (path : BORepeat Q e o (BUCoeff Q e o A B g) i G)
    (hs : IntrinsicSum Q g e s)
    (hl : rc_count Q e o l) (hx : rc_count Q e o x)
    (ll : am_mul Q e o l l a) (ax : Within Q e o a x)
    (xx : IntrinsicSum Q x x b) (sb : am_mul Q e o s b n)
    (nn : IntrinsicSum Q n n m) (mm : am_mul Q e o m m t)
    (lx : am_mul Q e o l x c) (nc : am_mul Q e o n c d)
    (positive : ∀ j z, rc_count Q e o j → ¬ SameRow Q j o → Within Q e o j t →
      BUCoeff Q e o A B g j z → rc_count Q e o z)
    (total : BOTotal Q e o G m y) : Within Q e o d y := by
  have data := bu_data w (bu_law w hA hB hg)
  have src := bmag_size_data w data
  have dst := (bo_layer w data path).2
  have hn := count_mul w (rc_succ hg hs) (count_add w hx hx xx) sb
  have hm := count_add w hn hn nn
  have mt : Within Q e o m t := by
    rcases hs_row_cases w m o with mo|nm
    · exact ⟨t,count_mul w hm hm mm,an_swap w ((rc_add_zero w mo).mpr am_refl)⟩
    exact divisor_within w hm (aq_live w mm nm nm) ⟨m,hm,mm⟩
  have le := byu_prefix (m := m) w data
    (fun j z hj nj jm => positive j z hj nj (within_trans w jm mt)) path
  obtain ⟨u,first⟩ := bo_exists w src (rc_null am_refl) hn
  obtain ⟨v,raw⟩ := bo_exists w (bo_sum_data w src) (rc_null am_refl) hm
  have bound := (byu_large w hA hB hg ng hs hl hx ll ax xx sb nn mm lx nc positive first raw).2
  refine within_trans w bound (bxz_scan w (bo_sum_data w src) (bo_sum_data w dst) ?_ hm raw total)
  intro j r q hj _ jm left right
  exact bxz_scan w src dst (fun k a b hk nk kj => le k a b hk nk (within_trans w kj jm))
    hj left right

#print axioms byu_ladder
#print axioms byu_square
#print axioms byu_large
#print axioms byu_last
#print axioms byu_prefix
#print axioms byu_lower
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
