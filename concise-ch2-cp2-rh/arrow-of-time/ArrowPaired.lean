import ArrowHistory

/-! Growth, joint outputs and the least fixed collection for paired evaluation. -/

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C E F G H I J N R S T U V W Y Z : X}
variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- If A=1−p and B=1−q are inverse shifts, then Aq=−p. Hence
    |A|²=3|p|² gives 3|q|²=1 without choosing a square root. -/
theorem thermal_pair_third (w : rw_marked Q e o f M D P)
    (pp : ap_value Q e o p p a) (aa : IntrinsicSum Q a a t)
    (tt : IntrinsicSum Q t t e) (ta : IntrinsicSum Q t a m)
    (Ap : IntrinsicSum Q A p e) (ac : am_star Q e o A C) (AC : am_mul Q e o A C m)
    (AB : am_mul Q e o A B e) (Bq : IntrinsicSum Q B q e) (neg : IntrinsicSum Q e n o)
    (qq : ap_value Q e o q q b) :
    ∃ s, IntrinsicSum Q b b s ∧ IntrinsicSum Q s b e := by
  have g := an_group w
  have rA := ad_axis w AB
  obtain ⟨j,Aq,_⟩ := am_total w rA q
  have ej := ag_distrib w Bq AB Aq (am_one_right w rA)
  obtain ⟨_,jp⟩ := g.reversible.toProbeSum.total j p
  have zo := g.cancel (az_rotate w ej jp Ap) ((rc_add_zero w am_refl).mpr am_refl) am_refl
  have pj := an_swap w ((ag_rows w am_refl am_refl zo).mp jp)
  have jj := aq_norm w pp (sign_mul w neg pj) (an_self w neg) (sign_unit w neg) am_one_left
  obtain ⟨_,mb,_⟩ := am_total w (am_closed w AC (am_star_axis w (am_star_rev w ac))) b
  have ma := am_move w mb am_refl am_refl (ap_unique w (aq_norm w qq Aq ac AC mb) jj)
  have na : ¬ SameRow Q a o := by
    intro ao
    have to' := am_trans (am_rev ((rc_add_zero w ao).mp aa)) ao
    exact am_one_live w (am_trans (am_rev ((rc_add_zero w to').mp tt)) to')
  obtain ⟨s,bb⟩ := g.reversible.toProbeSum.total b b
  obtain ⟨d,sb⟩ := g.reversible.toProbeSum.total s b
  obtain ⟨_,ab,_⟩ := am_total w pp.1 b
  obtain ⟨_,tb,_⟩ := am_total w (an_sum_axis w pp.1 pp.1 aa) b
  obtain ⟨_,as',_⟩ := am_total w pp.1 s
  obtain ⟨_,ad,_⟩ := am_total w pp.1 d
  have eq := g.single (ag_distrib w bb ab ab as') (ad_right w g aa ab ab tb)
  have sum := ag_distrib w sb (am_move w as' am_refl am_refl eq) ab ad
  have de := (am_cancel w na ad (am_one_right w pp.1)).mpr
    (g.single sum (ad_right w g ta tb ab ma))
  exact ⟨s,bb,(ag_rows w am_refl am_refl de).mp sb⟩

/-- A nonzero scalar pairing strictly inside the product of the two
    radii is attained on the requested shell. Divide the fixed row
    by the scalar, then use the two contacts above its inverse radius. -/
theorem thermal_pair_interpolate (w : rw_marked Q e o f M D P) (ee : Q e e)
    (uu : ap_value Q e o u u h) (pp : ap_value Q e o p p a)
    (na : ¬ SameRow Q a o) (rp : Aligned Q e p)
    (lt : ro_less Q e o a b) (prod : am_mul Q e o h m b) :
    ∃ v, ap_value Q e o v v m ∧ ap_value Q e o u v p := by
  have ph : ro_positive Q e o h := by
    obtain ⟨_,pg,ag⟩ := lt
    have pb := ro_rise w (ro_diag w pp) pg ag
    exact ⟨ro_diag w uu,fun z => pb.2 ((am_zero w prod).mpr (.inl z))⟩
  have np : ¬ SameRow Q p o := fun z => na ((ah_anisotropic w pp).mpr z)
  obtain ⟨i,ri,_,_,pi',_⟩ := am_inverse w rp np
  obtain ⟨d,iu,_⟩ := am_total w ri u
  obtain ⟨_,pd,_⟩ := am_total w rp d
  have pu := am_move w pd am_refl am_refl (am_rev (am_assoc w pi' iu am_one_left pd))
  obtain ⟨q,_,pq,qp,_⟩ := am_star_total w rp
  obtain ⟨_,mul,_⟩ := am_total w rp q
  have pa := am_move w mul am_refl am_refl (ap_unique w (hs_pair_product w qp mul) pp)
  obtain ⟨r,dd,_⟩ := ap_total w d d
  obtain ⟨_,ar,_⟩ := am_total w pp.1 r
  have ah := am_move w ar am_refl am_refl (ap_unique w (aq_norm w dd pu pq pa ar) uu)
  have pr : ro_positive Q e o r :=
    ⟨ro_diag w dd,fun z => ph.2 ((am_zero w ah).mpr (.inr z))⟩
  obtain ⟨s,_,_,_,rs,_⟩ := am_inverse w dd.1 pr.2
  have hs := am_compose w ah rs (am_one_right w pp.1)
  have sm := (ro_dilate w ph hs prod).mpr lt
  obtain ⟨_,_,two,_⟩ := ah_sum w am_unit am_unit
  obtain ⟨v,_,dv,_,vv,_,_⟩ := thermal_frame_split w ee two dd pr rs sm
  exact ⟨v,vv,ap_linear w ((thermal_contact_one w ee).mp dv) pu (am_one_right w rp)⟩

/-- The matched radius satisfies m + t = 1 and t s = m.
    All its points are available as partner inputs. -/
theorem thermal_pair_sphere (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {U' : X → Prop} (ux : U' x) (xx : ap_value Q e o x x s) :
    ∃ u m t, ap_value Q e o u u m ∧ IntrinsicSum Q m t e ∧
      ro_positive Q e o t ∧ am_mul Q e o t s m ∧
      ∀ v, ap_value Q e o v v m → MatchedRows Q e o K L U' v := by
  obtain ⟨d,xd,_⟩ := (compact_entries w kc).2.2 x
  obtain ⟨r,h,_,m,t,a,_,u,xr,er,_,_,_,read,mt,ht,ta,_,_,_,da,ball,uu,minus,_,_⟩ :=
    thermal_reading w kc lp xd
  have es := (ag_rows w am_refl (ap_unique w xr xx) am_refl).mp er
  obtain ⟨_,_,_,hm⟩ := (zonal_coordinate (sign:=true) w xx am_refl es).mp read
  have pt := inverse_positive w (ro_rise w (ro_diag w xx) (ro_unit w) (an_swap w es)) ht
  obtain ⟨_,ts,_⟩ := am_total w (ad_axis w (am_reverse w ht)) s
  refine ⟨u,m,t,uu,mt,pt,am_move w ts am_refl am_refl
    (am_rev (am_assoc w (am_reverse w ht) hm am_one_left ts)),?_⟩
  intro v vv
  have sh := (shell_equations (p:=e) w vv).2.mpr (an_swap w mt)
  exact ⟨(hs_ball w sh).mpr ((hs_ball w minus).mp ball),x,d,ux,xd,
    (lp v v d).mpr ((hs_partner w).mpr ⟨t,a,sh,ta,.inr (am_reverse w da)⟩)⟩

/-- Halve the second sixth root v. The two shifts A=1−v/2 and C=A*
    satisfy C=vA. Their product is three times the squared radius of v/2. -/
theorem thermal_pair_shift_full (w : rw_marked Q e o f M D P) :
    ∃ p a t A C m v n, Aligned Q e p ∧ ap_value Q e o p p a ∧
      IntrinsicSum Q a a t ∧ IntrinsicSum Q t t e ∧ IntrinsicSum Q t a m ∧
      ro_positive Q e o m ∧ IntrinsicSum Q A p e ∧ am_star Q e o A C ∧
      am_mul Q e o A C m ∧ am_mul Q e o v A C ∧
      IntrinsicSum Q p p v ∧ IntrinsicSum Q e n o ∧ hs_cube Q e o v n := by
  have g := an_group w
  obtain ⟨u,v,pair⟩ := sixth_pair w
  obtain ⟨n,neg⟩ := g.reversible.onto e o
  have cv := sixth_cube w (sixth_reverse w pair) neg
  have vu := (sixth_reverse w pair).2.2
  have nv : ¬ SameRow Q v o := fun z => am_one_live w ((am_zero w vu).mpr (.inl z))
  obtain ⟨_,vs,prod⟩ := sixth_norm w (z := v) ⟨n,cv,sign_unit w neg⟩
  have sv := am_star_move w vs am_refl ((am_cancel w nv prod vu).mpr am_refl)
  have ru := ad_axis w pair.2.2
  have rv := pair.1
  obtain ⟨_,rd,two,_⟩ := ah_sum w am_unit am_unit
  obtain ⟨p,pd⟩ := ap_divide w rd rv (ri_two_live w two)
  have rp := ad_axis w pd
  have pp := (ri_double w two).mp (aq_comm w pd rd)
  obtain ⟨r,rr,pr,_⟩ := am_star_total w rp
  obtain ⟨_,rs⟩ := g.reversible.toProbeSum.total r r
  have rr' := (ag_rows w am_refl am_refl
    (am_star_congr w (ap_star_add w pr pr pp rs) sv am_refl)).mp rs
  obtain ⟨t,pt⟩ := g.reversible.toProbeSum.total p r
  have tt := raq_medial w pp rr' pt pt (an_swap w pair.2.1)
  obtain ⟨a,pa,_⟩ := am_total w rp r
  have diag := hs_pair_product w (am_star_rev w pr) pa
  obtain ⟨_,pu,_⟩ := am_total w rp u
  have aa := (ag_rows w am_refl am_refl (ri_half_unique w
    (ad_right w g pp pu pu vu) tt am_refl)).mp (ag_distrib w rr' pa pa pu)
  obtain ⟨A,rA,up,_⟩ := ah_sum w ru rp
  obtain ⟨C,rC,vr,_⟩ := ah_sum w rv rr
  have Ap := thermal_regroup w up pp pair.2.1
  have rC' := az_rotate w rr' (an_swap w vr) pair.2.1
  have ac := ap_star_add w (am_star_rev w sv) pr up vr
  obtain ⟨U,ue⟩ := g.reversible.toProbeSum.total u e
  obtain ⟨_,ve⟩ := g.reversible.toProbeSum.total v e
  have AA := thermal_regroup w up (an_swap w Ap) ue
  have CC := thermal_regroup w vr rC' ve
  obtain ⟨_,vA,_⟩ := am_total w rv A
  obtain ⟨_,vU,_⟩ := am_total w rv U
  have doubled := ag_distrib w AA vA vA vU
  have unit := ag_distrib w ue vu (am_one_right w rv) vU
  have scaled := am_move w vA am_refl am_refl
    (ri_half_unique w doubled CC (g.single (an_swap w unit) ve))
  obtain ⟨m,ta⟩ := g.reversible.toProbeSum.total t a
  obtain ⟨j,pC,_⟩ := am_total w rp C
  obtain ⟨_,AC,_⟩ := am_total w rA C
  have Aj := ad_right w g Ap AC pC am_one_left
  have aj := ag_distrib w rC' pa pC (am_one_right w rp)
  have tp := an_swap w (az_rotate w pp pt vr)
  have mj := thermal_regroup w ta aj tp
  have norm := am_move w AC am_refl am_refl
    (g.cancel (an_swap w Aj) (an_swap w mj) am_refl)
  have np : ¬ SameRow Q p o := by
    intro z
    exact nv (am_trans (am_rev ((rc_add_zero w z).mp pp)) z)
  have pos : ro_positive Q e o a := ⟨ro_diag w diag,fun z => np ((ah_anisotropic w diag).mp z)⟩
  exact ⟨p,a,t,A,C,m,v,n,rp,diag,aa,tt,ta,
    ro_rise w (ro_add w pos.1 pos.1 aa) pos ta,Ap,ac,norm,scaled,pp,neg,cv⟩

/-- The original inverse-shift construction uses only the two radii.
    The exceptional output also needs the half-root identity above. -/
theorem thermal_pair_shift (w : rw_marked Q e o f M D P) :
    ∃ p a t A C m v n, Aligned Q e p ∧ ap_value Q e o p p a ∧
      IntrinsicSum Q a a t ∧ IntrinsicSum Q t t e ∧ IntrinsicSum Q t a m ∧
      ro_positive Q e o m ∧ IntrinsicSum Q A p e ∧ am_star Q e o A C ∧
      am_mul Q e o A C m ∧ am_mul Q e o v A C ∧
      IntrinsicSum Q e n o ∧ hs_cube Q e o v n := by
  obtain ⟨p,a,t,A,C,m,v,n,rp,diag,aa,tt,ta,pm,Ap,ac,norm,scaled,_,neg,cv⟩ :=
    thermal_pair_shift_full w
  exact ⟨p,a,t,A,C,m,v,n,rp,diag,aa,tt,ta,pm,Ap,ac,norm,scaled,neg,cv⟩

/-- Two partner cells can give labels whose compact pairing is −1.
    The squared sizes required of the two input pairings are 1/4 and 1/3. -/
theorem thermal_pair_inputs (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    ∃ p q a b x y, Aligned Q e p ∧ Aligned Q e q ∧
      ap_value Q e o p p a ∧ ap_value Q e o q q b ∧
      (∃ t, IntrinsicSum Q a a t ∧ IntrinsicSum Q t t e) ∧
      (∃ t, IntrinsicSum Q b b t ∧ IntrinsicSum Q t b e) ∧
      (∀ u v, ap_value Q e o u v p → L u v x) ∧
      (∀ u v, ap_value Q e o u v q → L u v y) ∧ K x y o := by
  obtain ⟨p,a,t,A,C,m,v,n,rp,pp,aa,tt,ta,pm,Ap,ac,AC,vA,neg,cv⟩ := thermal_pair_shift w
  have rA := ad_axis w AC
  have nA : ¬ SameRow Q A o := fun z => pm.2 ((am_zero w AC).mpr (.inl z))
  obtain ⟨B,rB,_,_,AB,_⟩ := am_inverse w rA nA
  obtain ⟨q,rq,qB,_⟩ := ah_subtract w am_unit rB
  have Bq := an_swap w qB
  obtain ⟨b,qq,_⟩ := ap_total w q q
  have third := thermal_pair_third w pp aa tt ta Ap ac AC AB Bq neg qq
  obtain ⟨y,cy,ry⟩ := denominator_cube w rA
  obtain ⟨x,cx,rx⟩ := denominator_cube w rB
  obtain ⟨z,cz,_⟩ := denominator_cube w (am_star_axis w (am_star_rev w ac))
  obtain ⟨_,yx,_⟩ := am_total w ry x
  have unit : hs_cube Q e o e e := ⟨e,am_one_left,am_one_left⟩
  have inv := am_move w yx am_refl am_refl (cube_same w (hs_cube_product w cy cx AB yx) unit)
  have BC := aq_comm w (am_compose w vA AB (am_one_right w (ad_axis w vA))) rB
  obtain ⟨_,xz,_⟩ := am_total w rx z
  have prod := am_move w xz am_refl am_refl (cube_same w (hs_cube_product w cx cz BC xz) cv)
  have xy := hs_pair_product w (am_star_rev w (cube_adjoint w ac cy cz)) prod
  refine ⟨p,q,a,b,x,y,rp,rq,pp,qq,⟨t,aa,tt⟩,third,?_,?_,
    (kc _ _ _).mpr ⟨n,xy,o,o,neg,am_zero_left,am_zero_left⟩⟩
  · intro u v uv
    obtain ⟨c,pc⟩ := (an_group w).reversible.onto p o
    obtain ⟨d,AA,Ad⟩ := cy
    exact (lp _ _ _).mpr ⟨p,c,y,uv,pc,⟨A,d,ro_back w Ap pc,AA,Ad⟩,.inr inv⟩
  intro u v uv
  obtain ⟨c,qc⟩ := (an_group w).reversible.onto q o
  obtain ⟨d,BB,Bd⟩ := cx
  exact (lp _ _ _).mpr ⟨q,c,x,uv,qc,⟨B,d,ro_back w Bq qc,BB,Bd⟩,.inr (am_reverse w inv)⟩

/-- The product of the squared radii of two matched shells
    exceeds both squared lengths used in the inverse shifts. -/
theorem thermal_pair_window (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (high : ro_less Q e o r s)
    (half : IntrinsicSum Q h h e) (mt : IntrinsicSum Q m t e)
    (pt : ro_positive Q e o t) (ts : am_mul Q e o t s m)
    (sq : ro_real_square Q e o a)
    (aa : IntrinsicSum Q a a i) (ii : IntrinsicSum Q i i e)
    (bb : IntrinsicSum Q b b j) (jb : IntrinsicSum Q j b e) :
    ¬ SameRow Q a o ∧ ¬ SameRow Q b o ∧
    ∃ B, am_mul Q e o h m B ∧ ro_less Q e o a B ∧ ro_less Q e o b B := by
  have add := (an_group w).reversible.toProbeSum.total
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  have ar := am_star_axis w (ro_self w pr.1)
  obtain ⟨k,rk⟩ := add r e
  have pk := ro_rise w pr.1 (ro_unit w) rk
  have ak := am_star_axis w (ro_self w pk.1)
  have timesThree : ∀ {x y z}, IntrinsicSum Q x x y → IntrinsicSum Q y x z →
      am_mul Q e o k x z := by
    intro x y z xx yx
    obtain ⟨l,kl,_⟩ := am_total w ak x
    exact am_move w kl am_refl am_refl ((an_group w).single
      (ad_right w (an_group w) rk ((ri_double w two).mpr xx) am_one_left kl) yx)
  have kb := timesThree bb jb
  have ra := (ri_double w two).mpr aa
  have ri := (ri_double w two).mpr ii
  have ni := (inverse_positive w pr ri).2
  have na : ¬ SameRow Q a o := fun ao => ni ((am_zero w ra).mpr (.inr ao))
  obtain ⟨l,ia⟩ := add i a
  have ab := (ro_dilate w pk (timesThree aa ia) kb).mpr
    ⟨a,⟨sq,na⟩,defect_assoc w ia aa ii⟩
  obtain ⟨B,hm,_⟩ := am_total w (ad_axis w (am_reverse w ((ri_double w two).mpr half))) m
  have BB := ad_right w (an_group w) half hm hm am_one_left
  obtain ⟨c,rt,_⟩ := am_total w ar t
  have tb := (ro_dilate w pr rt ((ri_double w two).mpr BB)).mpr
    ((ro_dilate w pt (aq_comm w rt (am_star_axis w (ro_self w pt.1))) ts).mp high)
  obtain ⟨d,mb⟩ := add m B
  have lt := (ro_dilate w pk kb (timesThree BB mb)).mpr ((thermal_translate w mt mb).mp tb)
  exact ⟨na,(inverse_positive w pk kb).2,B,hm,ro_trans w ab lt,lt⟩

/-- The unit and its compact diagonal give enough room for
    both pairings on the matched shells of the same input. -/
theorem thermal_pair_shells (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {U' : X → Prop} (unit : U' e) (ud : U' d) (ed : K e e d)
    (sq : ro_real_square Q e o a)
    (aa : IntrinsicSum Q a a i) (ii : IntrinsicSum Q i i e)
    (bb : IntrinsicSum Q b b j) (jb : IntrinsicSum Q j b e) :
    ¬ SameRow Q a o ∧ ¬ SameRow Q b o ∧
    ∃ u h m B, ap_value Q e o u u h ∧ MatchedRows Q e o K L U' u ∧
      am_mul Q e o h m B ∧ ro_less Q e o a B ∧ ro_less Q e o b B ∧
      ∀ v, ap_value Q e o v v m → MatchedRows Q e o K L U' v := by
  have one := ap_scalar w am_unit
  obtain ⟨u,h,l,uu,hl,pl,le,matchU⟩ := thermal_pair_sphere w kc lp unit one
  have half := (ag_rows w am_refl ((am_cancel w pl.2
    (am_one_right w (ad_axis w le)) le).mp am_refl) am_refl).mp hl
  obtain ⟨r,base,_,rr,rc⟩ := (hs_compact w).mp ((kc _ _ _).mp ed)
  have two := (shell_equations (m:=o) w one).1.mp base
  obtain ⟨s,g,dd,_,rg,ng,gz⟩ := thermal_radius_step w one two rr rc
  have high : ro_less Q e o r s := ⟨g,⟨ng,fun z => am_one_live w (gz.mp z)⟩,rg⟩
  obtain ⟨_,m,t,_,mt,pt,ts,matchV⟩ := thermal_pair_sphere w kc lp ud dd
  obtain ⟨na,nb,B,hm,ap,bp⟩ := thermal_pair_window w two high half mt pt ts sq aa ii bb jb
  exact ⟨na,nb,u,h,m,B,uu,matchU u uu,hm,ap,bp,matchV⟩

/-- The two sets of measured cells before taking any contact
    readings on the inputs themselves. -/
def PairedOutputs (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (U' : X → Prop) (z : X) : Prop :=
  (∃ x y, U' x ∧ U' y ∧ K x y z) ∨
  ∃ u v, MatchedRows Q e o K L U' u ∧ MatchedRows Q e o K L U' v ∧ L u v z

theorem thermal_pair_map (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    {U' V' : X → Prop} (sub : ∀ z, U' z → V' z) :
    ∀ z, PairedOutputs Q e o K L U' z → PairedOutputs Q e o K L V' z := by
  have send : ∀ z, MatchedRows Q e o K L U' z → MatchedRows Q e o K L V' z := by
    rintro z ⟨ball,x,i,ux,xi,zi⟩
    exact ⟨ball,x,i,sub x ux,xi,zi⟩
  rintro z (⟨x,y,ux,uy,hit⟩|⟨x,y,ux,uy,hit⟩)
  · exact .inl ⟨x,y,sub x ux,sub y uy,hit⟩
  exact .inr ⟨x,y,send x ux,send y uy,hit⟩

/-- Every nonempty input produces all unit names. -/
theorem thermal_pair_unit (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {U' : X → Prop} (ux : U' x) : ∀ z, SameRow Q e z → PairedOutputs Q e o K L U' z := by
  obtain ⟨_,xx,_⟩ := ap_total w x x
  obtain ⟨u,m,_,uu,_,_,_,sphere⟩ := thermal_pair_sphere w kc lp ux xx
  have orth : ∃ v, ap_value Q e o v v m ∧ ap_value Q e o u v o := by
    rcases ro_cases w m with zero|live
    · exact ⟨u,uu,ap_compat w uu am_refl am_refl zero⟩
    obtain ⟨v,⟨_,_,vv,uv⟩,_⟩ := frame_complete w uu live
    exact ⟨v,vv,uv⟩
  obtain ⟨v,vv,uv⟩ := orth
  intro z ez
  exact .inr ⟨u,v,sphere u uu,sphere v vv,
    (lp _ _ _).mpr ((ac_move w am_refl am_refl ez).2 (ac_unit w uv).2)⟩

/-- The two partner outputs in the second image share one input.
    They print the blank in the third image on the compact side. -/
theorem thermal_pair_blank (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {U' : X → Prop} (unit : U' e) :
    let F := PairedOutputs Q e o K L
    (∃ u v t x y, MatchedRows Q e o K L (F U') u ∧ MatchedRows Q e o K L (F U') v ∧
      MatchedRows Q e o K L (F U') t ∧ L u v x ∧ L u t y ∧ K x y o) ∧
    ∀ z, SameRow Q o z → F (F (F U')) z := by
  intro F
  obtain ⟨d,ed,_⟩ := (compact_entries w kc).2.2 e
  have start : F U' e := thermal_pair_unit w kc lp unit e am_refl
  have diag : F U' d := .inl ⟨e,e,unit,unit,ed⟩
  obtain ⟨p,q,a,b,x,y,rp,rq,pp,qq,⟨_,aa,ii⟩,⟨_,bb,jb⟩,first,second,xy⟩ :=
    thermal_pair_inputs w kc lp
  obtain ⟨na,nb,u,_,_,_,uu,mu,hm,ap,bp,sphere⟩ :=
    thermal_pair_shells w kc lp start diag ed (ro_diag w pp) aa ii bb jb
  obtain ⟨v,vv,uv⟩ := thermal_pair_interpolate w ee uu pp na rp ap hm
  obtain ⟨t,tt,ut⟩ := thermal_pair_interpolate w ee uu qq nb rq bp hm
  have vx := first u v uv
  have ty := second u t ut
  refine ⟨⟨u,v,t,x,y,mu,sphere v vv,sphere t tt,vx,ty,xy⟩,?_⟩
  intro z oz
  exact .inl ⟨x,y,.inr ⟨u,v,mu,sphere v vv,vx⟩,.inr ⟨u,t,mu,sphere t tt,ty⟩,
    (kc _ _ _).mpr ((ac_move w am_refl am_refl oz).1 ((kc _ _ _).mp xy))⟩

/-- Unit-start replacement. The successor clause uses PairedOutputs alone. See thermal_pair_keep for retention. -/
def PairedAfter (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (n : X) (V' : X → Prop) : Prop :=
  ∀ F : X → (X → Prop) → Prop,
    (∀ i, SameRow Q i o → F i (SameRow Q e)) →
    (∀ i j W', F i W' → IntrinsicSum Q i e j →
      F j (PairedOutputs Q e o K L W')) → F n V'

/-- Each paired image reaches the full cell peak. Its strict
    increase and the new answer require no retention of input rows. -/
theorem thermal_pair_maximum (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {U' : X → Prop} (run : PairedAfter Q e o K L n U') :
    ∃ x r, RadiusPeak Q e o U' x r := by
  refine run (fun _ V' => ∃ x r, RadiusPeak Q e o V' x r) ?_ ?_
  · intro i iz
    have unit := ap_scalar w am_unit
    refine ⟨e,e,am_refl,unit,?_⟩
    intro y t ey yy
    exact thermal_le_same w (ap_unique w yy (ap_compat w unit ey ey am_refl))
  rintro _ _ _ ⟨x,_,top⟩ _
  obtain ⟨d,s,_,xd,_,_,_,_,peak,_⟩ := thermal_output_peak w ee kc lp top
  exact ⟨d,s,.inl ⟨x,x,top.1,top.1,xd⟩,peak.2.1,
    fun y t hit yy => peak.2.2 y t (hit.elim Or.inl (fun h => .inr (.inl h))) yy⟩

theorem thermal_pair_labels (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    {U' : X → Prop} (run : PairedAfter Q e o K L n U') :
    ∀ z, U' z → TableLabels K L z := by
  refine run (fun _ V' => ∀ z, V' z → TableLabels K L z) ?_ ?_
  · exact fun _ _ z ez => ⟨o,o,.inl ((kc _ _ _).mpr
      ((ac_move w am_refl am_refl ez).1 (ac_unit w (ap_zero w o)).1))⟩
  rintro _ _ _ _ _ z (⟨x,y,_,_,hit⟩|⟨x,y,_,_,hit⟩)
  · exact ⟨x,y,.inl hit⟩
  exact ⟨x,y,.inr hit⟩

theorem thermal_pair_after (K L : X → X → X → Prop) (cn : rc_count Q e o n) :
    ∃ V', PairedAfter Q e o K L n V' := by
  refine rc_induct cn (fun i => ∃ V', PairedAfter Q e o K L i V') ?_ ?_
  · exact fun i iz => ⟨SameRow Q e,fun _ start _ => start i iz⟩
  rintro i j _ ⟨V',run⟩ ij
  exact ⟨PairedOutputs Q e o K L V',fun F start next => next i j V' (run F start next) ij⟩

theorem thermal_pair_keep (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {U' : X → Prop} (run : PairedAfter Q e o K L n U') :
    (∀ z, SameRow Q e z → U' z) ∧ (∀ z, U' z → PairedOutputs Q e o K L U' z) := by
  refine run (fun _ V' => (∀ z, SameRow Q e z → V' z) ∧
    ∀ z, V' z → PairedOutputs Q e o K L V' z) ?_ ?_
  · exact fun _ _ => ⟨fun _ h => h,thermal_pair_unit w kc lp (U':=SameRow Q e) (x:=e) am_refl⟩
  rintro i j V' ⟨start,keep⟩ _
  exact ⟨fun z hz => keep z (start z hz),thermal_pair_map Q e o K L keep⟩

/-- The new peak makes a previously unanswered test succeed.
    Every earlier row and hence every earlier test still occurs. -/
theorem thermal_pair_new_test (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {U' : X → Prop} (run : PairedAfter Q e o K L n U') :
    let V' := PairedOutputs Q e o K L U'
    (∀ z, U' z → V' z) ∧
    (∀ t, (∃ a, U' a ∧ LabelMate K L e a t) → ∃ a, V' a ∧ LabelMate K L e a t) ∧
    ∃ x m d s h t, RadiusPeak Q e o U' x m ∧ K x x d ∧
      (∃ u, MatchedRows Q e o K L U' u ∧ L u u d) ∧
      IntrinsicSum Q e m h ∧ hs_cube Q e o h d ∧ am_mul Q e o d d s ∧
      RadiusPeak Q e o V' d s ∧ ro_less Q e o m s ∧ (∀ z, U' z → ¬ SameRow Q d z) ∧
      TableLabels K L t ∧ LabelMate K L e d t ∧ ¬ ∃ a, U' a ∧ LabelMate K L e a t := by
  intro V'
  have keep := (thermal_pair_keep w kc lp run).2
  obtain ⟨x,m,peak⟩ := thermal_pair_maximum w ee kc lp run
  obtain ⟨d,s,h,xd,matchD,em,cube,ds,high,ms,fresh⟩ := thermal_output_peak w ee kc lp peak
  have label : TableLabels K L d := ⟨x,x,.inl xd⟩
  obtain ⟨t,lt,dt⟩ := thermal_mate_total w ee kc lp label
  refine ⟨keep,?_,x,m,d,s,h,t,peak,xd,matchD,em,cube,ds,
    ⟨.inl ⟨x,x,peak.1,peak.1,xd⟩,high.2.1,
      fun y t hit yy => high.2.2 y t (hit.elim Or.inl (fun h => .inr (.inl h))) yy⟩,ms,fresh,lt,dt,?_⟩
  · rintro p ⟨a,ua,ap⟩
    exact ⟨a,keep a ua,ap⟩
  rintro ⟨a,ua,at'⟩
  exact fresh a ua (thermal_mate_single w ee kc lp label (thermal_pair_labels w kc run a ua) dt at')

/-- Any nonempty collection closed under the two tables already
    contains every reached row. Applying the two tables to the
    least such collection gives precisely that collection back. -/
theorem thermal_pair_least (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    let F := PairedOutputs Q e o K L
    let H' := ReachedRows Q e o K L
    H' e ∧ (∀ z, F H' z ↔ H' z) ∧
    ∀ U' : X → Prop, (∃ x, U' x) → (∀ z, F U' z → U' z) → ∀ z, H' z → U' z := by
  intro F H'
  have least : ∀ U' : X → Prop, (∃ x, U' x) → (∀ z, F U' z → U' z) → ∀ z, H' z → U' z := by
    rintro U' ⟨x,ux⟩ closed
    have unit := closed e (thermal_pair_unit w kc lp ux e am_refl)
    have zero := (thermal_pair_blank w ee kc lp unit).2
    have one := thermal_pair_map Q e o K L closed
    have two := thermal_pair_map Q e o K L one
    refine thermal_reached_least (fun z oz => closed z (one z (two z (zero z oz)))) ?_
    rintro z (old|new)
    · exact old
    exact closed z new
  obtain ⟨start,fixed⟩ := thermal_reached_fixed w K L
  have sub : ∀ z, F H' z → H' z := fun z fz => (fixed z).mp (.inr fz)
  have unit := thermal_pair_unit w kc lp (start o am_refl) e am_refl
  have back := least (F H') ⟨e,unit⟩ (thermal_pair_map Q e o K L sub)
  exact ⟨sub e unit,fun z => ⟨sub z,back z⟩,least⟩

/-- On any collection containing the unit, all contact readings
    together add precisely the unit's partner label. -/
theorem thermal_output_contact (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {U' : X → Prop} (ue : U' e) (z : X) :
    CellOutputs Q e o K L U' z ↔ PairedOutputs Q e o K L U' z ∨ SameRow Q o z := by
  constructor
  · rintro (h|h|⟨x,y,_,_,xy,hit⟩)
    · exact .inl (.inl h)
    · exact .inl (.inr h)
    exact .inr (am_rev (((ac_partner_zero w ((lp x y z).mp hit)).1 ee).mpr xy))
  rintro ((h|h)|oz)
  · exact .inl h
  · exact .inr (.inl h)
  have pole := ((thermal_contact_cell w ee kc lp).2 e e).1.mpr ee
  exact .inr (.inr ⟨e,e,ue,ue,ee,
    (lp _ _ _).mpr ((ac_move w am_refl am_refl oz).2 ((lp _ _ _).mp pole))⟩)

theorem thermal_empty_matched (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {U' W' : X → Prop} (cover : ∀ z, W' z → U' z ∨ SameRow Q o z)
    (mz : MatchedRows Q e o K L W' z) :
    MatchedRows Q e o K L U' z ∨ SameRow Q o z := by
  obtain ⟨ball,x,i,wx,xi,zi⟩ := mz
  rcases cover x wx with ux|ox
  · exact .inl ⟨ball,x,i,ux,xi,zi⟩
  have xe := (shell_unit (x:=x) w kc lp).1.mpr (am_rev ox)
  have ie := (compact_entries w kc).2.1 x x i e xi xe
  exact .inr (am_rev ((shell_unit (x:=z) w kc lp).2.mp
    ((lp _ _ _).mpr ((ac_move w am_refl am_refl ie).2 ((lp _ _ _).mp zi)))))

/-- A cell with a blank input prints the unit on either face. -/
theorem thermal_empty_print (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (empty : SameRow Q o x ∨ SameRow Q o y)
    (cell : K x y z ∨ L x y z) : SameRow Q e z := by
  have pair : ap_value Q e o x y o := by
    rcases empty with ox|oy
    · exact ap_compat w (ap_zero w y) ox am_refl am_refl
    exact ap_null w ((am_is_zero w).mpr (am_rev oy)) x
  rcases cell with hit|hit
  · exact (compact_entries w kc).2.1 x y e z ((kc _ _ _).mpr (ac_unit w pair).1) hit
  exact (partner_entries w lp).2.1 x y e z ((lp _ _ _).mpr (ac_unit w pair).2) hit

/-- Evaluating the blank once gives exactly two rows. -/
theorem thermal_initial_sheet (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (a : X) :
    RetainedRows Q e o K L (SameRow Q o) a ↔ SameRow Q e a ∨ SameRow Q o a := by
  have empty : ∀ z, MatchedRows Q e o K L (SameRow Q o) z → SameRow Q o z := by
    intro z hit
    rcases thermal_empty_matched w kc lp (U':=fun _ => False)
        (W':=SameRow Q o) (fun _ oz => .inr oz) hit with bad|ok
    · obtain ⟨_,_,_,no,_⟩ := bad
      exact no.elim
    exact ok
  constructor
  · rintro (oa|⟨x,y,ox,_,ka⟩|⟨x,y,mx,_,la⟩)
    · exact .inr oa
    · exact .inl (thermal_empty_print w kc lp (.inl ox) (.inl ka))
    exact .inl (thermal_empty_print w kc lp (.inl (empty _ mx)) (.inr la))
  rintro (ea|oa)
  · exact .inr (.inl ⟨o,o,am_refl,am_refl,
      (kc _ _ _).mpr ((ac_move w am_refl am_refl ea).1 (ac_unit w (ap_zero w o)).1)⟩)
  exact .inl oa

/-- A blank input adds no new matched or compact output when the
    transverse unit reading is available. -/
theorem thermal_remove_empty (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {U' W' : X → Prop} (unit : ∀ z, SameRow Q e z → U' z)
    (cover : ∀ z, W' z → U' z ∨ SameRow Q o z) :
    ∀ z, PairedOutputs Q e o K L W' z → PairedOutputs Q e o K L U' z := by
  obtain ⟨_,u,v,_,_,_,_,mu,mv,_,_,_,_,_,uv⟩ := thermal_output_frame w kc lp
  have send : ∀ x, MatchedRows Q e o K L (SameRow Q e) x → MatchedRows Q e o K L U' x := by
    rintro x ⟨ball,y,a,ey,ya,xa⟩
    exact ⟨ball,y,a,unit y ey,ya,xa⟩
  have out : ∀ z, SameRow Q e z → PairedOutputs Q e o K L U' z :=
    fun z ez => .inr ⟨u,v,send _ mu,send _ mv,
      (lp _ _ _).mpr ((ac_move w am_refl am_refl ez).2 ((lp _ _ _).mp uv))⟩
  rintro z (⟨x,y,wx,wy,kz⟩|⟨x,y,mx,my,lz⟩)
  · rcases cover x wx with ux|ox
    · rcases cover y wy with uy|oy
      · exact .inl ⟨x,y,ux,uy,kz⟩
      exact out z (thermal_empty_print w kc lp (.inr oy) (.inl kz))
    exact out z (thermal_empty_print w kc lp (.inl ox) (.inl kz))
  rcases thermal_empty_matched w kc lp cover mx with ux|ox
  · rcases thermal_empty_matched w kc lp cover my with uy|oy
    · exact .inr ⟨x,y,ux,uy,lz⟩
    exact out z (thermal_empty_print w kc lp (.inr oy) (.inr lz))
  exact out z (thermal_empty_print w kc lp (.inl ox) (.inr lz))

/-- A full observation of the completed input agrees with cell
    replacement on the smaller collection. -/
theorem thermal_output_sheet (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {U' W' : X → Prop} (unit : ∀ z, SameRow Q e z → U' z)
    (keep : ∀ z, U' z → CellOutputs Q e o K L U' z)
    (cover : ∀ z, W' z ↔ U' z ∨ SameRow Q o z) :
    ∀ z, RetainedRows Q e o K L W' z ↔ CellOutputs Q e o K L U' z := by
  have sub : ∀ z, U' z → W' z := fun z uz => (cover z).mpr (.inl uz)
  have ue := unit e am_refl
  have bare := thermal_remove_empty w kc lp unit (fun z => (cover z).mp)
  intro z
  have read := thermal_output_contact w ee kc lp ue z
  constructor
  · rintro (wz|cells)
    · rcases (cover z).mp wz with uz|oz
      · exact keep z uz
      exact read.mpr (.inr oz)
    exact read.mpr (.inl (bare z cells))
  intro hit
  rcases (thermal_output_contact w ee kc lp (sub _ ue) z).mp
      (thermal_output_map Q e o K L sub z hit) with cells|oz
  · exact .inr cells
  exact .inl ((cover z).mpr (.inr oz))

/-- The two constructions agree one evaluation apart after
    completion by the unit's partner label. The next outputs need
    no such completion. -/
theorem thermal_output_history (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {U' : X → Prop} (run : OutputAfter Q e o K L n U') :
    ∃ j W', IntrinsicSum Q n e j ∧ RetentionAfter Q e o K L (SameRow Q o) j W' ∧
      (∀ z, W' z ↔ U' z ∨ SameRow Q o z) ∧
      ∀ z, RetainedRows Q e o K L W' z ↔ CellOutputs Q e o K L U' z := by
  let seen := fun i (V' : X → Prop) => ∃ j W', IntrinsicSum Q i e j ∧
    RetentionAfter Q e o K L (SameRow Q o) j W' ∧ ∀ z, W' z ↔ V' z ∨ SameRow Q o z
  have reach : OutputAfter Q e o K L n U' ∧ seen n U' := by
    refine run (fun i V' => OutputAfter Q e o K L i V' ∧ seen i V') ?_ ?_
    · intro i iz
      have first : IntrinsicSum Q i e e := an_swap w ((rc_add_zero w iz).mpr am_refl)
      have base : RetentionAfter Q e o K L (SameRow Q o) i (SameRow Q o) :=
        fun _ start _ => start i iz
      exact ⟨fun _ start _ => start i iz,e,_,first,thermal_retention_step base first,
        thermal_initial_sheet w kc lp⟩
    rintro i j V' ⟨earlier,b,W',ib,prev,cover⟩ ij
    obtain ⟨unit,keep⟩ := thermal_output_keep w ee kc lp earlier
    have same := thermal_output_sheet w ee kc lp unit keep cover
    obtain ⟨c,jc⟩ := (an_group w).reversible.toProbeSum.total j e
    have bc := (ag_rows w ((an_group w).single ib ij) am_refl am_refl).mpr jc
    refine ⟨fun F start next => next i j V' (earlier F start next) ij,
      c,_,jc,thermal_retention_step prev bc,?_⟩
    intro z
    refine (same z).trans ⟨fun hit => .inl hit,?_⟩
    rintro (hit|oz)
    · exact hit
    exact (thermal_output_contact w ee kc lp (unit e am_refl) z).mpr (.inr oz)
  obtain ⟨j,W',nj,prev,cover⟩ := reach.2
  obtain ⟨unit,keep⟩ := thermal_output_keep w ee kc lp run
  exact ⟨j,W',nj,prev,cover,thermal_output_sheet w ee kc lp unit keep cover⟩

/-- Even changing every name of the blank in an input has no
    effect on the two tables of paired outputs. -/
theorem thermal_output_independent (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {U' V' : X → Prop} (unit : ∀ z, SameRow Q e z → U' z)
    (same : ∀ z, (U' z ∨ SameRow Q o z) ↔ (V' z ∨ SameRow Q o z)) :
    (∀ z, PairedOutputs Q e o K L U' z ↔ PairedOutputs Q e o K L V' z) ∧
    ∀ z, CellOutputs Q e o K L U' z ↔ PairedOutputs Q e o K L V' z ∨ L e e z := by
  have vu : ∀ z, SameRow Q e z → V' z := by
    intro z ez
    exact ((same z).mp (.inl (unit z ez))).resolve_right
      (fun oz => am_one_live w (am_trans ez (am_rev oz)))
  have pair : ∀ z, PairedOutputs Q e o K L U' z ↔ PairedOutputs Q e o K L V' z :=
    fun z => ⟨thermal_remove_empty w kc lp vu (fun a ha => (same a).mp (.inl ha)) z,
      thermal_remove_empty w kc lp unit (fun a ha => (same a).mpr (.inl ha)) z⟩
  refine ⟨pair,?_⟩
  intro z
  have pole := ((thermal_contact_cell w ee kc lp).2 e e).1.mpr ee
  refine (thermal_output_contact w ee kc lp (unit e am_refl) z).trans ?_
  constructor
  · rintro (p|oz)
    · exact .inl ((pair z).mp p)
    exact .inr ((lp _ _ _).mpr ((ac_move w am_refl am_refl oz).2 ((lp _ _ _).mp pole)))
  rintro (p|lz)
  · exact .inl ((pair z).mpr p)
  exact .inr ((partner_entries w lp).2.1 e e o z pole lz)

/-- Adding contact outputs at each step affects only blank names.
    The next paired cells agree exactly. -/
theorem thermal_pair_history (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {U' : X → Prop} (run : PairedAfter Q e o K L n U') :
    ∃ V', OutputAfter Q e o K L n V' ∧
      (∀ z, (V' z ∨ SameRow Q o z) ↔ (U' z ∨ SameRow Q o z)) ∧
      ∀ z, PairedOutputs Q e o K L V' z ↔ PairedOutputs Q e o K L U' z := by
  let together := fun i (A' : X → Prop) => ∃ B', OutputAfter Q e o K L i B' ∧
    ∀ z, (B' z ∨ SameRow Q o z) ↔ (A' z ∨ SameRow Q o z)
  have same : together n U' := by
    refine run together ?_ ?_
    · exact fun i iz => ⟨SameRow Q e,fun _ start _ => start i iz,fun _ => Iff.rfl⟩
    rintro i j A' ⟨B',past,agree⟩ ij
    have beginB := (thermal_output_keep w ee kc lp past).1
    have pair := (thermal_output_independent w ee kc lp beginB agree).1
    refine ⟨CellOutputs Q e o K L B',fun F start next => next i j B' (past F start next) ij,?_⟩
    intro z
    have full := thermal_output_contact w ee kc lp (beginB e am_refl) z
    have step := full.trans (show (_ ∨ SameRow Q o z) ↔ (_ ∨ SameRow Q o z) from
      ⟨Or.imp (pair z).mp (fun h => h),Or.imp (pair z).mpr (fun h => h)⟩)
    exact ⟨fun h => h.elim step.mp Or.inr,fun h => .inl (step.mpr h)⟩
  obtain ⟨V',out,agree⟩ := same
  exact ⟨V',out,agree,(thermal_output_independent w ee kc lp
    (thermal_output_keep w ee kc lp out).1 agree).1⟩

/-- Exactly the same rows are reached from the lone unit by
    paired replacement as from the blank by retaining the old rows.
    A row seen after i retentions is present by i paired evaluations
    unless it is blank, in which case three evaluations suffice. -/
theorem thermal_pair_union (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    ∀ z, ReachedRows Q e o K L z ↔ ∃ n U', PairedAfter Q e o K L n U' ∧ U' z := by
  intro z
  have compare : ∀ i A', PairedAfter Q e o K L i A' →
      ∃ j W', IntrinsicSum Q i e j ∧ RetentionAfter Q e o K L (SameRow Q o) j W' ∧
        ∀ a, W' a ↔ A' a ∨ SameRow Q o a := by
    intro i A' run
    obtain ⟨B',out,agree,_⟩ := thermal_pair_history w ee kc lp run
    obtain ⟨j,W',ij,full,cover,_⟩ := thermal_output_history w ee kc lp out
    exact ⟨j,W',ij,full,fun a => (cover a).trans (agree a)⟩
  constructor
  · rintro ⟨i,V',ret,hz⟩
    obtain ⟨A',run⟩ := thermal_pair_after K L (thermal_retention_count ret)
    obtain ⟨j,W',ij,full,cover⟩ := compare i A' run
    have old := (thermal_retention_unique w full j _ (thermal_retention_step ret ij)
      am_refl z).mpr (.inl hz)
    rcases (cover z).mp old with hit|zero
    · exact ⟨i,A',run,hit⟩
    let F := PairedOutputs Q e o K L
    have plus := (an_group w).reversible.toProbeSum.total
    obtain ⟨r,two⟩ := plus e e
    obtain ⟨s,three⟩ := plus r e
    have first : IntrinsicSum Q o e e := an_swap w ((rc_add_zero w am_refl).mpr am_refl)
    refine ⟨s,F (F (F (SameRow Q e))),?_,
      (thermal_pair_blank w ee kc lp (U':=SameRow Q e) am_refl).2 z zero⟩
    intro R' start next
    exact next _ _ _ (next _ _ _ (next _ _ _ (start o am_refl) first) two) three
  rintro ⟨i,A',run,hit⟩
  obtain ⟨j,W',_,ret,cover⟩ := compare i A' run
  exact ⟨j,W',ret,(cover z).mpr (.inl hit)⟩

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
