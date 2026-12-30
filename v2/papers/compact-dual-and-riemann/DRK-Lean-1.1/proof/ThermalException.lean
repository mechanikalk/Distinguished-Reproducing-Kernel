import ThermalReconstruction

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

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f h k l t : X}

/-- Opposite rows force the same singleton outputs. This includes the matched face. -/
theorem thermal_opposite_singletons (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (L : X → X → X → Prop)
    (hk : IntrinsicSum Q h k o) :
    let F := PairedOutputs Q e o K L
    let T := thermal_rebuild_trace F (ReachedRows Q e o K L)
    (∀ z, K h h z ↔ K k k z) ∧
    (∀ z, F (SameRow Q h) z ↔ F (SameRow Q k) z) ∧
    ∀ z, T h h z ↔ T k k z := by
  intro F T
  obtain ⟨n,neg⟩ := (an_group w).reversible.onto e o
  have diag : ∀ {x y i}, IntrinsicSum Q x y o → K x x i → K y y i := by
    intro x y i xy hit
    obtain ⟨r,xx,shift⟩ := (kc x x i).mp hit
    exact (kc _ _ _).mpr ⟨r,aq_norm w xx (sign_mul w neg xy) (an_self w neg)
      (sign_unit w neg) am_one_left,shift⟩
  have send : ∀ {x y z} {U : X → Prop}, IntrinsicSum Q x y o → U y →
      F (SameRow Q x) z → F U z := by
    intro x y z U xy uy
    have move : ∀ {r s i}, SameRow Q x r → SameRow Q x s → K r s i → K y y i :=
      fun xr xs hit => diag xy ((kc _ _ _).mpr
        ((ac_move w (am_rev xr) (am_rev xs) am_refl).1 ((kc _ _ _).mp hit)))
    have matched : ∀ {v}, MatchedRows Q e o K L (SameRow Q x) v →
        MatchedRows Q e o K L U v := by
      rintro v ⟨ball,r,i,xr,ri,vi⟩
      exact ⟨ball,y,i,uy,move xr xr ri,vi⟩
    rintro (⟨r,s,xr,xs,hit⟩|⟨u,v,mu,mv,hit⟩)
    · exact .inl ⟨y,y,uy,uy,move xr xs hit⟩
    exact .inr ⟨u,v,matched mu,matched mv,hit⟩
  have kh := an_swap w hk
  exact ⟨fun _ => ⟨diag hk,diag kh⟩,fun _ => ⟨send hk am_refl,send kh am_refl⟩,
    fun _ => ⟨fun hit => ⟨hit.1,fun _ uk _ => send hk uk (hit.2 _ am_refl am_refl)⟩,
      fun hit => ⟨hit.1,fun _ uh _ => send kh uh (hit.2 _ am_refl am_refl)⟩⟩⟩

/-- The collision labels k,l re-emit the first positive peak h.
    The same test l distinguishes h from k in the trace by the reached blank. -/
theorem thermal_exception_return (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e t) (cube : hs_cube Q e o t h)
    (hk : IntrinsicSum Q h k o) (kl : am_mul Q e o k l e) :
    let F := PairedOutputs Q e o K L
    let H := ReachedRows Q e o K L
    let T := thermal_rebuild_trace F H
    let V := F (SameRow Q e)
    let W := F V
    K e e h ∧ V h ∧ ¬ V k ∧ H h ∧
    Q k l ∧ K k l h ∧ L k l o ∧ K h l o ∧
    T k l h ∧ T h l o ∧ ¬ T k l o ∧
    (∀ z, F (SameRow Q h) z ↔ F (SameRow Q k) z) ∧
    (∀ z, T h h z ↔ T k k z) ∧
    ∃ b, W b ∧ ¬ V b ∧ K h h b ∧ K k k b ∧ T h h b ∧ T k k b := by
  intro F H T V W
  have unit := ap_scalar w am_unit
  have eh : K e e h := by
    obtain ⟨c,tt,tc⟩ := cube
    exact (kc _ _ _).mpr ⟨e,unit,t,c,two,tt,tc⟩
  have vh : V h := .inl ⟨e,e,am_refl,am_refl,eh⟩
  have nh : ¬ SameRow Q h o := fun z => ri_two_live w two ((hs_cube_zero w cube).mp z)
  obtain ⟨n,neg⟩ := (an_group w).reversible.onto e o
  have sh := cube_adjoint w (ap_star_add w am_star_one am_star_one two two) cube cube
  have sk := ac_star_product w (an_self w neg) sh (sign_mul w neg hk) (sign_mul w neg hk)
  have pair := hs_pair_product w (inverse_adjoint w sk kl kl) kl
  have contact := (thermal_contact_one w ee).mpr pair
  obtain ⟨pole,ret⟩ := (thermal_contact_cell w ee kc lp).2 k l
  have out := ((ret contact).2 h).mpr eh
  have phl := ap_linear w pair (sign_mul w neg (an_swap w hk))
    (am_one_right w (am_star_axis w (an_self w neg)))
  have blank : K h l o := (kc _ _ _).mpr ⟨n,phl,o,o,neg,am_zero_left,am_zero_left⟩
  have no : ¬ K k l o := fun hit => nh ((compact_entries w kc).2.1 k l h o out hit)
  have ne : ¬ SameRow Q h k := fun eq => no ((kc _ _ _).mpr
    ((ac_move w eq am_refl am_refl).1 ((kc _ _ _).mp blank)))
  obtain ⟨he,fixH,_⟩ := thermal_pair_least w ee kc lp
  have hh := (fixH h).mp (.inl ⟨e,e,he,he,eh⟩)
  have ho := (thermal_reached_fixed w K L).1 o am_refl
  have miss : ¬ T k l o := by
    intro hit
    obtain ⟨_,alone,links⟩ := thermal_rebuild_detect w ee kc lp
    exact no (((hs_links_cells w kc lp).1 k l).mp
      ((links k l).mp ⟨o,hit,((alone o).mpr am_refl).2⟩))
  obtain ⟨diag,single,trace⟩ := thermal_opposite_singletons w kc L hk
  have base : RadiusPeak Q e o (SameRow Q e) e e :=
    ⟨am_refl,unit,fun _ _ ey yy =>
      thermal_le_same w (ap_unique w yy (ap_compat w unit ey ey am_refl))⟩
  obtain ⟨d,s,_,_,ed,_,_,_,_,_,_,_,peak,_,tie,_⟩ := thermal_retained_peak w kc lp base
  have hd := (compact_entries w kc).2.1 e e h d eh ed
  have hs := ap_compat w peak.2.1 (am_rev hd) (am_rev hd) am_refl
  have ks := aq_norm w hs (sign_mul w neg hk) (an_self w neg) (sign_unit w neg) am_one_left
  have gap : ¬ V k := fun vk =>
    ne (am_trans hd (am_rev ((tie k s (.inr vk) ks).mp am_refl)))
  have high : RadiusPeak Q e o V h s :=
    ⟨vh,hs,fun y r hy yy => peak.2.2 y r (.inr hy) yy⟩
  obtain ⟨b,_,_,hb,_,_,_,_,_,_,fresh⟩ := thermal_output_peak w ee kc lp high
  have home := (fixH b).mp (.inl ⟨h,h,hh,hh,hb⟩)
  have tb : T h h b := ⟨home,fun _ uh _ => .inl ⟨h,h,uh,uh,hb⟩⟩
  exact ⟨eh,vh,gap,hh,contact,out,pole.mpr contact,blank,
    ⟨hh,fun _ uk ul => .inl ⟨k,l,uk,ul,out⟩⟩,
    ⟨ho,fun _ uh ul => .inl ⟨h,l,uh,ul,blank⟩⟩,miss,single,trace,
    b,.inl ⟨h,h,vh,vh,hb⟩,(fun vb => fresh b vb am_refl),hb,(diag b).mp hb,tb,(trace b).mp tb⟩

variable {d s a i q m : X}

/-- With h = 2³ and h² = s, the squared matched radius m = s/(1+s)
    satisfies 3/4 < m². Indeed, writing t = 1−m gives
    mt + t < 2t < 1/4. -/
theorem thermal_exception_window (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (cube : hs_cube Q e o d h)
    (hh : am_mul Q e o h h s)
    (mt : IntrinsicSum Q m t e) (pt : ro_positive Q e o t)
    (ts : am_mul Q e o t s m)
    (aa : IntrinsicSum Q a a i) (ii : IntrinsicSum Q i i e)
    (ia : IntrinsicSum Q i a q) :
    ∃ r, am_mul Q e o m m r ∧ ro_less Q e o q r := by
  have g := an_group w
  have add := g.reversible.toProbeSum.total
  obtain ⟨c,dd,dc⟩ := cube
  have pd := ro_rise w (ro_unit w).1 (ro_unit w) two
  have pc := ro_times w pd pd dd
  have ph := ro_times w pd pc dc
  have ed : ro_less Q e o e d := ⟨e,ro_unit w,two⟩
  have ec := ro_trans w ed ((ro_dilate w pd (am_one_right w (ad_axis w dd)) dd).mp ed)
  have eh := ro_trans w ed ((ro_dilate w pd (am_one_right w (ad_axis w dd)) dc).mp ec)
  have hs := (ro_dilate w ph (am_one_right w (ad_axis w hh)) hh).mp eh
  have rt := am_star_axis w (ro_self w pt.1)
  have rm := am_closed w ts (am_star_axis w (ro_self w (ro_times w ph ph hh).1))
  obtain ⟨u,tu,_⟩ := am_total w (ad_axis w dd) t
  obtain ⟨v,cv,_⟩ := am_total w (am_star_axis w (ro_self w pc.1)) u
  have lt : ro_less Q e o m e := ⟨t,pt,mt⟩
  have ht := am_compose w (aq_comm w dc (ad_axis w cv)) tu cv
  have ve := ro_trans w ((ro_dilate w pt (aq_comm w ht rt) ts).mp hs) lt
  have ca := am_compose w dd ((ri_double w two).mpr aa) ((ri_double w two).mpr ii)
  have ua := (ro_dilate w pc cv ca).mpr ve
  obtain ⟨r,mm,_⟩ := am_total w rm m
  obtain ⟨b,tm,_⟩ := am_total w rt m
  have rb := ad_right w g mt mm tm am_one_left
  have bt := (ro_dilate w pt tm (am_one_right w rt)).mp lt
  obtain ⟨j,bj⟩ := add b t
  have ju := (thermal_translate w (an_swap w bj) ((ri_double w two).mp tu)).mp bt
  have rj := az_rotate w rb bj mt
  have qa := thermal_regroup w ia aa ii
  obtain ⟨z,qj⟩ := add q j
  have ze := (thermal_translate w qj qa).mp (ro_trans w ju ua)
  exact ⟨r,mm,(thermal_translate w (an_swap w qj) (an_swap w rj)).mpr ze⟩

/-- The negative of the first peak is itself an output in the second
    stage. The two matched rows have a common compact source h = 8. -/
theorem thermal_exception_reach (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e d) (cube : hs_cube Q e o d h)
    (hk : IntrinsicSum Q h k o) :
    let F := PairedOutputs Q e o K L
    let H := ReachedRows Q e o K L
    let V := F (SameRow Q e)
    F V k ∧ H k ∧
    ∀ U : X → Prop, U h → ∃ u v,
      MatchedRows Q e o K L U u ∧ MatchedRows Q e o K L U v ∧ L u v k := by
  intro F H V
  have eh : K e e h := by
    obtain ⟨c,dd,dc⟩ := cube
    exact (kc _ _ _).mpr ⟨e,ap_scalar w am_unit,d,c,two,dd,dc⟩
  have sh := cube_adjoint w (ap_star_add w am_star_one am_star_one two two) cube cube
  have rh := am_star_axis w sh
  obtain ⟨s,hh,_⟩ := am_total w rh h
  have hs := hs_pair_product w sh hh
  obtain ⟨p,a,i,A,C,q,v,n,rp,_,aa,ii,ia,pq,Ap,ac,AC,_,pp,neg,cv⟩ :=
    thermal_pair_shift_full w
  have AA := hs_pair_product w (am_star_rev w ac) AC
  obtain ⟨l,cl,_⟩ := denominator_cube w rp
  obtain ⟨_,hl,_⟩ := am_total w rh l
  have ln := am_move w hl am_refl am_refl
    (cube_same w (hs_cube_product w cube cl ((ri_double w two).mpr pp) hl) cv)
  obtain ⟨_,kl,_⟩ := am_total w (az_diff_axis w rh (am_null w) hk) l
  have inv := am_move w kl am_refl am_refl
    (an_unique w (ad_right w (an_group w) hk ln kl am_zero_left) (an_swap w neg))
  obtain ⟨z,az⟩ := (an_group w).reversible.onto A o
  obtain ⟨c,pc,pl⟩ := cl
  have emit : ∀ U : X → Prop, U h → ∃ u v,
      MatchedRows Q e o K L U u ∧ MatchedRows Q e o K L U v ∧ L u v k := by
    intro U uh
    obtain ⟨u,m,t,uu,mt,pt,ts,sphere⟩ := thermal_pair_sphere w kc lp uh hs
    obtain ⟨r,mm,qr⟩ := thermal_exception_window w two cube hh mt pt ts aa ii ia
    obtain ⟨v,vv,uv⟩ := thermal_pair_interpolate w ee uu AA pq.2 (ad_axis w AC) qr mm
    exact ⟨u,v,sphere u uu,sphere v vv,(lp _ _ _).mpr
      ⟨A,z,l,uv,az,⟨p,c,ro_back w (an_swap w Ap) az,pc,pl⟩,.inr (am_reverse w inv)⟩⟩
  obtain ⟨he,fixH,_⟩ := thermal_pair_least w ee kc lp
  have home := (fixH h).mp (.inl ⟨e,e,he,he,eh⟩)
  exact ⟨.inr (emit V (.inl ⟨e,e,am_refl,am_refl,eh⟩)),
    (fixH k).mp (.inr (emit H home)),emit⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
