import BSgReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l n p q s t v x : X}
variable {E L N : X} {H : X → X → Prop}

/-- The finite prefix bound is independent of the sign of the
    multiplier and of the clearing count. -/
theorem bex_early (w : rw_marked Q e o f M D P) (data : BOData Q e o H)
    (hj : Whole Q e o j) (hc : rc_count Q e o c) :
    ∃ h, rc_count Q e o h ∧ ∀ d l s y, rc_count Q e o d → Within Q e o d c →
      rc_count Q e o l → BOScan Q e o (BSpSlice Q e o H l) o d s →
      am_mul Q e o j s y → ∀ u, am_mul Q e o h l u → Box Q e o y u := by
  rcases hj with hj|⟨k,hk,kj⟩
  · exact bsp_prefix_bound w data hj hc
  obtain ⟨h,hh,early⟩ := bsp_prefix_bound w data hk hc
  refine ⟨h,hh,?_⟩
  intro d l s y hd dc hl scan js u hu
  obtain ⟨z,ks,_⟩ := am_total w (cd_axis w hk) s
  exact be_neg w (ad_right w (an_group w) kj ks js am_zero_left)
    (early d l s z hd dc hl scan ks u hu)

/-- Add L to every scaled prefix before weighting by its gap.
    The late terms are nonpositive. Each early term costs at most
    n E, and their number is at most c. -/
theorem bex_cost (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (hk : Whole Q e o k) (hc : rc_count Q e o c)
    (hL : rc_count Q e o L) (hE : rc_count Q e o E) (cost : am_mul Q e o n E N)
    (early : ∀ d s y, rc_count Q e o d → Within Q e o d c →
      BOScan Q e o (BSpSlice Q e o H l) o d s → am_mul Q e o k s y →
      ∀ u, IntrinsicSum Q y L u → Within Q e o u E)
    (late : ∀ d s y, rc_count Q e o d → ¬ SameRow Q d o → Within Q e o c d →
      Within Q e o d n → BOScan Q e o (BSpSlice Q e o H l) o d s → am_mul Q e o k s y →
      ∀ u, IntrinsicSum Q y L u → Within Q e o u o)
    (mix : BSpMix Q e o H n l i a b) :
    ∃ v x y z t, rc_count Q e o v ∧ Within Q e o v i ∧ Within Q e o v c ∧
      am_mul Q e o k b x ∧ am_mul Q e o L a y ∧ am_mul Q e o v N z ∧
      IntrinsicSum Q x y t ∧ Within Q e o t z := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  have hN := count_mul w hn hE cost
  have rk := am_star_axis w (whole_real w hk)
  have rL := cd_axis w hL
  refine mix (fun j a b => ∃ v x y z t,
    rc_count Q e o v ∧ Within Q e o v j ∧ Within Q e o v c ∧
    am_mul Q e o k b x ∧ am_mul Q e o L a y ∧ am_mul Q e o v N z ∧
    IntrinsicSum Q x y t ∧ Within Q e o t z) ?_ ?_
  · intro j a b jo ao bo
    exact ⟨o,o,o,o,o,rc_null am_refl,
      ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev jo)⟩,⟨c,hc,(zero c).1⟩,
      am_move w (am_zero_right w rk) am_refl (am_rev bo) am_refl,
      am_move w (am_zero_right w rL) am_refl (am_rev ao) am_refl,
      am_zero_left,(zero o).1,bo_inside w⟩
  rintro j d a b s r u A B hj ⟨v,x,y,z,t,hv,vj,vc,kb,La,vN,xy,old⟩
    jd dn scan _ _ hr rn rs ar bu
  have hd := rc_succ hj jd
  obtain ⟨q,ks,_⟩ := am_total w rk s
  obtain ⟨p,_,Lr⟩ := cd_mul w hL hr
  obtain ⟨h,ku,_⟩ := am_total w rk u
  obtain ⟨X',kB,_⟩ := am_total w rk B
  obtain ⟨Y,LA,_⟩ := am_total w rL A
  obtain ⟨m,qL⟩ := plus q L
  obtain ⟨g,rm,_⟩ := am_total w (cd_axis w hr) m
  obtain ⟨T,tg⟩ := plus t g
  have hp := ag_distrib w qL (packet_commute w ks rs ku) (aq_comm w Lr (cd_axis w hr)) rm
  have both := bp_grid w xy hp tg (ag_distrib w bu kb ku kB) (ag_distrib w ar La Lr LA)
  obtain ⟨f',hf,dg|cg⟩ := rc_distance w hd hc
  · have dc : Within Q e o d c := ⟨f',hf,dg⟩
    obtain ⟨U,_,rE⟩ := cd_mul w hr hE
    have inc := within_trans w (be_mono w hr (early d s q hd dc scan ks m qL) rm rE)
      (be_mono w hE rn (aq_comm w rE (cd_axis w hE)) (aq_comm w cost (cd_axis w hE)))
    obtain ⟨V,ve⟩ := plus v e
    have hV := rc_succ hv ve
    obtain ⟨u',hu,vu⟩ := vj
    have Vd : Within Q e o V d := ⟨u',hu,bp_swap w vu jd ve⟩
    obtain ⟨Z,_,VN⟩ := cd_mul w hV hN
    exact ⟨V,X',Y,Z,T,hV,Vd,within_trans w Vd dc,kB,LA,VN,both,
      bds_harmonic_add w old inc tg (ad_right w grp ve vN am_one_left VN)⟩
  have inc := be_mono w hr (late d s q hd (roc_live w hj jd) ⟨f',hf,cg⟩ dn scan ks m qL)
    rm (am_zero_right w (cd_axis w hr))
  exact ⟨v,X',Y,z,T,hv,within_trans w vj ⟨e,count_one w,jd⟩,vc,kB,LA,vN,both,
    bds_harmonic_add w old inc tg (zero z).2⟩

/-- Since twice the total of the units is n²+n, the offset eight
    contributes at least four squares. One square pays the early
    cost, leaving a strict inequality after adding two squares. -/
theorem bex_head (w : rw_marked Q e o f M D P)
    (data : BOData Q e o H) (hj : Whole Q e o j) (hc : rc_count Q e o c)
    (two : IntrinsicSum Q e e p) (four : IntrinsicSum Q p p a)
    (eight : IntrinsicSum Q a a b)
    (late : ∀ d l s y z, rc_count Q e o d → ¬ SameRow Q d o → Within Q e o c d →
      rc_count Q e o l → ¬ SameRow Q l o → BACovers Q e o d l → BCnCovers Q e o d l →
      BOScan Q e o (BSpSlice Q e o H l) o d s → am_mul Q e o j s y →
      am_mul Q e o b l z → ∀ u, IntrinsicSum Q y z u → Within Q e o u o) :
    ∃ B, rc_count Q e o B ∧
      ∀ n v x s d q, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o B n →
        BOTotal Q e o (BODiv Q e o H) n v → am_mul Q e o j v x →
        am_mul Q e o n n s → IntrinsicSum Q s s d → IntrinsicSum Q x d q →
        Smaller Q e o q o := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have hp := rc_succ (count_one w) two
  have ha := count_add w hp hp four
  have hb := count_add w ha ha eight
  obtain ⟨h,hh,early⟩ := bex_early w data hj hc
  obtain ⟨f',hb'⟩ := plus h b
  have hf := count_add w hh hb hb'
  obtain ⟨B,hB,cf⟩ := cd_mul w hc hf
  refine ⟨B,hB,?_⟩
  intro n v x s d q hn nz bn total jv nn ss xd
  have hs := count_mul w hn hn nn
  have hd := count_add w hs hs ss
  have hv := bo_signed w (bo_sum_data w (bo_repeat_data w data)) total
  refine (bsp_compare w (rc_null am_refl)
    (whole_add w (whole_mul w hj hv jv) (.inl hd) xd)).resolve_left ?_
  rintro ⟨u,hu,ou⟩
  have hq := count_add w (rc_null am_refl) hu ou
  obtain ⟨l,hl,nl,triples⟩ := bcn_mass_cover w hn
  have cover := brv_mean_cover w triples
  obtain ⟨t,first⟩ := (bk_at_data w (ba_ones w) hn).1 e (count_one w) (am_one_live w)
  obtain ⟨v',lv,_⟩ := am_total w (cd_axis w hl) v
  have mix := bsp_abel w data hn hl cover first total lv
  obtain ⟨L,hL,bl⟩ := cd_mul w hb hl
  obtain ⟨J,_,hL'⟩ := cd_mul w hh hl
  obtain ⟨E,hE,fl⟩ := cd_mul w hf hl
  obtain ⟨N,_,nE⟩ := cd_mul w hn hE
  obtain ⟨i,X',Y,Z,T,hi,_,ic,jy,Lt,iN,XY,bound⟩ :=
    bex_cost w hn hj hc hL hE nE
      (fun m s y hm mc scan js u yu => bds_harmonic_add w
        (bk_upper w (early m l s y hm mc hl scan js J hL')) (bo_inside w) yu
        (ad_right w grp hb' hL' bl fl))
      (fun m s y hm nm cm mn scan js => late m l s y L hm nm cm hl nl
        (fun z hz nz zm => cover z hz nz (within_trans w zm mn))
        (fun z a g x v hz nz zm => triples z a g x v hz nz (within_trans w zm mn)) scan js bl)
      mix
  obtain ⟨R,_,ls⟩ := cd_mul w hl hs
  have upper := within_trans w bound (bsp_early w hn hl hf hi ic cf bn fl nE iN nn ls)
  obtain ⟨U,pt,_⟩ := am_total w (cd_axis w hp) t
  obtain ⟨V,at',_⟩ := am_total w (cd_axis w ha) t
  obtain ⟨W,bt,_⟩ := am_total w (cd_axis w hb) t
  obtain ⟨D,dd⟩ := plus d d
  have su := ba_lower w hn nn (ba_unit_at w hn first) ((ri_double w two).mp pt)
  have dv := bds_harmonic_add w su su ss (ad_right w grp four pt pt at')
  have dw := bds_harmonic_add w dv dv dd (ad_right w grp eight at' at' bt)
  obtain ⟨A,_,lD⟩ := cd_mul w hl (count_add w hd hd dd)
  have AY := be_mono w hl dw lD (bhc_assoc w (aq_comm w bl (cd_axis w hl)) bt Lt)
  obtain ⟨P',_,ld⟩ := cd_mul w hl hd
  obtain ⟨Q',hQ,lq⟩ := cd_mul w hl hq
  obtain ⟨S,QP⟩ := plus Q' P'
  have XA := az_rotate w (ag_distrib w xd (packet_commute w jv lv jy) ld lq)
    (ag_distrib w dd ld ld lD) QP
  have SR := within_trans w (bds_harmonic_add w (bo_inside w) AY XA XY) upper
  have PR := within_trans w ⟨Q',hQ,an_swap w QP⟩ SR
  exact read_no_back w ⟨s,hs,aq_live w nn nz nz,ss⟩ (be_order w hl nl hd hs ld ls PR)

#print axioms bex_early
#print axioms bex_cost
#print axioms bex_head
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
