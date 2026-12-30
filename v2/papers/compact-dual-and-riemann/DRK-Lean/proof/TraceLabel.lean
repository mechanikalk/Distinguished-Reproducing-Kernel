import ThermalThree

/-! A second-stage label supported only on genuine pairs of inputs. -/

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

/-- With m the matched squared radius at the unit and a = m², construct
    conjugates p,q with both trace and norm a. Their real part is ma.
    Thus the shifts B = 1 − p and C = 1 − q have norm one. -/
theorem trace_two_shifts (w : rw_marked Q e o f M D P)
    (pm : ro_positive Q e o m) (half : IntrinsicSum Q m m e)
    (mm : am_mul Q e o m m a) (two : IntrinsicSum Q e e h) :
    ∃ p q B C d, am_star Q e o p q ∧ am_mul Q e o p q a ∧
      IntrinsicSum Q B p e ∧ IntrinsicSum Q C q e ∧
      am_star Q e o B C ∧ am_mul Q e o B C e ∧
      IntrinsicSum Q B C d ∧ IntrinsicSum Q d a h := by
  have g := an_group w
  have add := g.reversible.toProbeSum.total
  have rm := ad_axis w mm
  have pa := ro_times w pm pm mm
  have me : ro_less Q e o m e := ⟨m,pm,half⟩
  have am := (ro_dilate w pm mm (am_one_right w rm)).mp me
  obtain ⟨r,ma,_⟩ := am_total w rm a
  have pr := ro_times w pm pa ma
  have sr := ro_self w pr.1
  have rr := ad_right w g half ma ma am_one_left
  have ra := (ro_dilate w pm ma mm).mp am
  obtain ⟨s,rrs,_⟩ := am_total w (am_star_axis w sr) r
  have re := ro_trans w ra (ro_trans w am me)
  have sa := ro_trans w ((ro_dilate w pr rrs (am_one_right w (am_star_axis w sr))).mp re) ra
  obtain ⟨_,⟨⟨b,sb,bb⟩,_⟩,sum⟩ := sa
  obtain ⟨i,turn⟩ := turn_exists w
  obtain ⟨j,rj,ij,_⟩ := am_star_total w (turn_axis w turn)
  obtain ⟨neg,unit⟩ := turn_star w turn ij
  obtain ⟨u,ib,_⟩ := am_total w (turn_axis w turn) b
  obtain ⟨v,jb,_⟩ := am_total w rj b
  obtain ⟨p,ru⟩ := add r u
  obtain ⟨q,rv⟩ := add r v
  obtain ⟨star,pq⟩ := ro_norm_sum w sr sb rrs bb sum ij neg unit ib jb ru rv
  have uv := ad_right w g neg ib jb am_zero_left
  have tr := raq_medial w rr uv ru rv ((rc_add_zero w am_refl).mpr am_refl)
  obtain ⟨B,rB,Bp,_⟩ := ah_subtract w am_unit (ad_axis w pq)
  obtain ⟨C,rC,Cq,_⟩ := ah_subtract w am_unit (am_star_axis w (am_star_rev w star))
  obtain ⟨D',_,adj,_⟩ := am_star_total w rB
  obtain ⟨_,Dq⟩ := add D' q
  have DC := g.cancel (an_swap w Dq) (an_swap w Cq)
    (am_star_congr w (ap_star_add w adj star Bp Dq) am_star_one am_refl)
  have bc := am_star_move w adj am_refl DC
  obtain ⟨z,BC,_⟩ := am_total w rB C
  obtain ⟨_,ea⟩ := add e a
  have pe := ap_scalar w (ad_axis w pq)
  have az := plane_gap w (ap_scalar w am_unit) (hs_pair_product w (am_star_rev w star) pq)
    (an_swap w Bp) (hs_pair_product w (am_star_rev w bc) BC)
    (ap_swap w pe star) pe ea (an_swap w tr)
  obtain ⟨d,trace⟩ := add B C
  exact ⟨p,q,B,C,d,star,pq,Bp,Cq,bc,am_move w BC am_refl am_refl
    (g.cancel az (an_swap w ea) am_refl),trace,raq_medial w Bp Cq trace tr two⟩

/-- The scalar norm multiplies by the squared dilation of a row. -/
theorem trace_two_norm_mul (w : rw_marked Q e o f M D P)
    (nx : NormAt Q e o x a) (ny : NormAt Q e o y b)
    (xy : am_mul Q e o x y z) (nz : NormAt Q e o z c) : am_mul Q e o a b c := by
  obtain ⟨u,xu,prod⟩ := nx
  obtain ⟨_,ab,_⟩ := am_total w (hs_pair_product w (am_star_rev w xu) prod).1 b
  exact am_move w ab am_refl am_refl (ap_unique w
    (aq_norm w (norm_pair_axis w ny) xy xu prod ab) (norm_pair_axis w nz))

/-- A boundary pairing of squared norm m² occurs on the sphere of squared
    radius m. The multiplier p/m has norm one, so both orders are available. -/
theorem trace_two_boundary (w : rw_marked Q e o f M D P)
    (uu : ap_value Q e o u u m) (pm : ro_positive Q e o m)
    (mm : am_mul Q e o m m a) (star : am_star Q e o p q)
    (pq : am_mul Q e o p q a) :
    ∃ v, ap_value Q e o v v m ∧ ap_value Q e o v u p ∧ ap_value Q e o u v q := by
  obtain ⟨l,lm⟩ := ap_divide w (ad_axis w mm) (ad_axis w pq) pm.2
  obtain ⟨s,i,li,prod⟩ := scalar_norm w (ad_axis w lm)
  have sa := trace_two_norm_mul w ⟨i,li,prod⟩ ⟨m,ro_self w pm.1,mm⟩ lm ⟨q,star,pq⟩
  have pa := ro_times w pm pm mm
  have unit := am_move w prod am_refl am_refl
    ((am_cancel w pa.2 (aq_comm w sa (am_star_axis w (ro_self w pa.1)))
      (am_one_right w (am_star_axis w (ro_self w pa.1)))).mpr am_refl)
  obtain ⟨v,lu,_⟩ := am_total w (ad_axis w lm) u
  have vu := ap_linear w uu lu lm
  exact ⟨v,aq_norm w uu lu li unit am_one_left,vu,ap_swap w vu star⟩

/-- For a quarter a, (2 − a)² = 3 + a². All integers and fractions
    in the computation use sums and products of the recovered unit. -/
theorem trace_two_square (w : rw_marked Q e o f M D P)
    (half : IntrinsicSum Q m m e) (quarter : IntrinsicSum Q a a m)
    (two : IntrinsicSum Q e e h) (three : IntrinsicSum Q h e j)
    (da : IntrinsicSum Q d a h) (dd : am_mul Q e o d d s)
    (aa : am_mul Q e o a a b) : IntrinsicSum Q j b s := by
  have g := an_group w
  have add := g.reversible.toProbeSum.total
  obtain ⟨l,dl,_⟩ := am_total w (ad_axis w dd) a
  have lm := ad_right w g da dl aa ((ri_double w two).mpr quarter)
  obtain ⟨r,dr⟩ := add d d
  have sl := ag_distrib w da dd dl (aq_comm w ((ri_double w two).mpr dr) (ad_axis w dd))
  obtain ⟨u,hh⟩ := add h h
  have rm := raq_medial w da da dr quarter hh
  obtain ⟨v,jm⟩ := add j m
  have vm := defect_assoc w jm half (defect_assoc w three two hh)
  have jr := (ag_rows w am_refl am_refl
    (g.cancel (an_swap w vm) (an_swap w rm) am_refl)).mp jm
  obtain ⟨_,jb⟩ := add j b
  exact (ag_rows w am_refl am_refl (g.cancel
    (an_swap w (defect_assoc w jb (an_swap w lm) jr)) (an_swap w sl) am_refl)).mp jb

/-- Cubing a conjugate pair with BC = 1 and B+C = 2−a leaves
    B³+C³ = (B+C) a². This is the small quantity used in the label. -/
theorem trace_two_cube_sum (w : rw_marked Q e o f M D P)
    (half : IntrinsicSum Q m m e) (quarter : IntrinsicSum Q a a m)
    (two : IntrinsicSum Q e e h) (da : IntrinsicSum Q d a h)
    (BC : am_mul Q e o B C e) (tr : IntrinsicSum Q B C d)
    (bx : hs_cube Q e o B x) (cy : hs_cube Q e o C y)
    (aa : am_mul Q e o a a b) (db : am_mul Q e o d b t) :
    IntrinsicSum Q x y t := by
  have g := an_group w
  have add := g.reversible.toProbeSum.total
  have rd := ad_axis w db
  have CB := am_reverse w BC
  obtain ⟨U,BB,BU⟩ := bx
  obtain ⟨V,CC,CV⟩ := cy
  obtain ⟨s,dd,_⟩ := am_total w rd d
  obtain ⟨j,three⟩ := add h e
  have jb := trace_two_square w half quarter two three da dd aa
  obtain ⟨A,Bd,_⟩ := am_total w (ad_axis w BC) d
  obtain ⟨E,Cd,_⟩ := am_total w (ad_axis w CB) d
  obtain ⟨r,UV⟩ := add U V
  have hr := raq_medial w (an_swap w (ag_distrib w tr BB BC Bd))
    (ag_distrib w tr CB CC Cd) two UV (ad_right w g tr Bd Cd dd)
  obtain ⟨_,eb⟩ := add e b
  have sum := (ag_rows w am_refl am_refl
    (g.cancel (az_rotate w three eb jb) hr am_refl)).mp eb
  have CU := aq_comm w (am_compose w BB BC (am_one_right w (ad_axis w BC))) (ad_axis w CB)
  have BV := aq_comm w (am_compose w CC CB (am_one_right w (ad_axis w CB))) (ad_axis w BC)
  obtain ⟨F,dU,_⟩ := am_total w rd U
  obtain ⟨G,dV,_⟩ := am_total w rd V
  obtain ⟨_,prod,_⟩ := am_total w rd r
  have dt := ag_distrib w sum (am_one_right w rd) db prod
  obtain ⟨_,xy⟩ := add x y
  have dj := raq_medial w (an_swap w (ad_right w g tr BU CU dU))
    (ad_right w g tr BV CV dV) tr xy (ag_distrib w UV dU dV prod)
  exact (ag_rows w am_refl am_refl (g.cancel dj dt am_refl)).mp xy

/-- The cube trace t is positive and smaller than m, so t² < a. -/
theorem trace_two_small (w : rw_marked Q e o f M D P)
    (pm : ro_positive Q e o m) (half : IntrinsicSum Q m m e)
    (mm : am_mul Q e o m m a) (quarter : IntrinsicSum Q a a m)
    (two : IntrinsicSum Q e e h) (da : IntrinsicSum Q d a h)
    (aa : am_mul Q e o a a b) (db : am_mul Q e o d b t) :
    ∃ s, NormAt Q e o t s ∧ ro_less Q e o s a := by
  have pa := ro_times w pm pm mm
  have pb := ro_times w pa pa aa
  have ph := ro_rise w (ro_unit w).1 (ro_unit w) two
  have me : ro_less Q e o m e := ⟨m,pm,half⟩
  have ae := ro_trans w (show ro_less Q e o a m from ⟨a,pa,quarter⟩) me
  have ah := ro_trans w ae (show ro_less Q e o e h from ⟨e,ro_unit w,two⟩)
  have zero : IntrinsicSum Q a o a := (rc_add_zero w am_refl).mpr am_refl
  have pd := (ro_pos_iff w).mpr ((thermal_translate w zero (an_swap w da)).mpr ah)
  have pt := ro_times w pd pb db
  have ba := (ro_dilate w pa aa (am_one_right w (ad_axis w aa))).mp ae
  have dh : ro_less Q e o d h := ⟨a,pa,da⟩
  obtain ⟨z,hb,_⟩ := am_total w (am_star_axis w (ro_self w ph.1)) b
  have rb := am_star_axis w (ro_self w pb.1)
  have tz := (ro_dilate w pb (aq_comm w db rb) (aq_comm w hb rb)).mp dh
  have tm := ro_trans w tz ((ro_dilate w ph hb ((ri_double w two).mpr quarter)).mp ba)
  have st := ro_self w pt.1
  obtain ⟨s,tt,_⟩ := am_total w (am_star_axis w st) t
  obtain ⟨_,mt,_⟩ := am_total w (ad_axis w mm) t
  exact ⟨s,⟨t,st,tt⟩,ro_trans w
    ((ro_dilate w pt tt (aq_comm w mt (am_star_axis w st))).mp tm)
    ((ro_dilate w pm mt mm).mp tm)⟩

/-- The parallelogram law gives |1−p|² ≤ 4 whenever |p|² < 1. -/
theorem trace_two_denominator (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e h) (four : IntrinsicSum Q h h j)
    (star : am_star Q e o p q) (pq : am_mul Q e o p q a)
    (small : ro_less Q e o a e) (Bp : IntrinsicSum Q B p e)
    (norm : NormAt Q e o B b) : RadialLe Q e o b j := by
  have add := (an_group w).reversible.toProbeSum.total
  have ee := ap_scalar w (am_unit (Q:=Q) (e:=e))
  have pp := hs_pair_product w (am_star_rev w star) pq
  have pe := ap_scalar w (ad_axis w pq)
  have ep := ap_swap w pe star
  obtain ⟨r,ea⟩ := add e a
  obtain ⟨s,qp⟩ := add q p
  have sb := plane_gap w ee pp (an_swap w Bp) (norm_pair_axis w norm) ep pe ea qp
  obtain ⟨c,sum⟩ := add e p
  obtain ⟨v,rs⟩ := add r s
  obtain ⟨n,rr⟩ := add r r
  have cc := thermal_blank_sum_norm w ee pp ep pe sum ea qp rs
  have rh := thermal_blank_le_add w (thermal_le_same w am_refl) (thermal_weak small) ea two
  exact thermal_le_trans w ⟨v,ro_diag w cc,an_swap w (defect_assoc w rs sb rr)⟩
    (thermal_blank_le_add w rh rh rr four)

/-- Any partner output k on ball inputs has a denominator D with D³ k = 1.
    If k = z³ then Dz has norm one. This rules out |z|² < 1/4. -/
theorem trace_two_no_partner (w : rw_marked Q e o f M D P)
    (half : IntrinsicSum Q m m e) (quarter : IntrinsicSum Q a a m)
    (two : IntrinsicSum Q e e h) (zk : hs_cube Q e o z k)
    (nz : NormAt Q e o z s) (small : ro_less Q e o s a)
    (bu : rball Q e o u) (bv : rball Q e o v)
    (out : ac_partner Q e o u v k) : False := by
  obtain ⟨B,l,shift,Bl,lk⟩ := partner_factor w bu bv out
  obtain ⟨p,n,uv,pn,en⟩ := (hs_affine w).mp shift
  obtain ⟨q,_,pq,qp,_⟩ := am_star_total w uv.1
  obtain ⟨r,prod,_⟩ := am_total w uv.1 q
  have lt := rball_cross w bu bv uv (ap_swap w uv pq) prod
  have rB := (cube_input w Bl).1
  obtain ⟨b,nb⟩ := scalar_norm w rB
  obtain ⟨j,four⟩ := (an_group w).reversible.toProbeSum.total h h
  have le := trace_two_denominator w two four pq prod lt (ro_back w en (an_swap w pn)) nb
  obtain ⟨x,Bz,_⟩ := am_total w rB z
  have nx := sixth_norm w (z:=x) ⟨e,hs_cube_product w Bl zk Bz lk,am_one_left⟩
  have sb := am_reverse w (trace_two_norm_mul w nb nz Bz nx)
  have ph := ro_rise w (ro_unit w).1 (ro_unit w) two
  have pj := ro_rise w ph.1 ph four
  have ja := am_compose w ((ri_double w two).mpr four)
    ((ri_double w two).mpr quarter) ((ri_double w two).mpr half)
  obtain ⟨_,js,_⟩ := am_total w (ad_axis w ja) s
  have ns := ro_diag w (norm_pair_axis w nz)
  have bound := thermal_le_scale w ns le sb (aq_comm w js (ad_axis w sb))
  exact ro_strict w (thermal_le_lt w bound ((ro_dilate w pj js ja).mp small)) am_refl

/-- An output in the second replacement occurs on a pair but on no
    singleton, even when all the original rows are allowed as inputs. -/
theorem trace_two_label (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    let F := PairedOutputs Q e o K L
    let T := thermal_rebuild_trace F (F (F (SameRow Q e)))
    ∃ k, (∃ x y, T x y k) ∧ ∀ a, ¬ T a a k := by
  intro F T
  have g := an_group w
  obtain ⟨u,m,l,uu,ml,pl,le,sphere⟩ :=
    thermal_pair_sphere w kc lp (U':=SameRow Q e) (x:=e) am_refl
      ((thermal_contact_one w ee).mp ee)
  have lm := am_congr w (am_one_right w (ad_axis w le)) le am_refl am_refl
  have pm := ro_pos_transfer w pl lm
  have half := (ag_rows w am_refl lm am_refl).mp ml
  obtain ⟨a,mm,_⟩ := am_total w uu.1 m
  have quarter := ad_right w g half mm mm am_one_left
  obtain ⟨h,two⟩ := g.reversible.toProbeSum.total e e
  obtain ⟨p,q,B,C,d,padj,pq,Bp,Cq,bc,BC,tr,da⟩ := trace_two_shifts w pm half mm two
  obtain ⟨v,vv,vu,uv⟩ := trace_two_boundary w uu pm mm padj pq
  obtain ⟨x,bx,rx⟩ := denominator_cube w (ad_axis w BC)
  obtain ⟨y,cy,_⟩ := denominator_cube w (ad_axis w (am_reverse w BC))
  have star := cube_adjoint w bc bx cy
  obtain ⟨_,prod,_⟩ := am_total w rx y
  have unit : hs_cube Q e o e e := ⟨e,am_one_left,am_one_left⟩
  have xy := am_move w prod am_refl am_refl (cube_same w (hs_cube_product w bx cy BC prod) unit)
  -- Both conjugates are first outputs on the same matched sphere.
  have first : ∀ {i j p B x y}, ap_value Q e o i j p →
      MatchedRows Q e o K L (SameRow Q e) i → MatchedRows Q e o K L (SameRow Q e) j →
      IntrinsicSum Q B p e → hs_cube Q e o B x → am_mul Q e o x y e →
      F (SameRow Q e) y := by
    rintro i j p B x y ij mi mj Bp ⟨r,BB,Br⟩ inv
    obtain ⟨n,pn⟩ := g.reversible.onto p o
    exact .inr ⟨i,j,mi,mj,(lp _ _ _).mpr
      ⟨p,n,x,ij,pn,⟨B,r,ro_back w Bp pn,BB,Br⟩,.inr inv⟩⟩
  have hx := first uv (sphere u uu) (sphere v vv) Cq cy (am_reverse w xy)
  have hy := first vu (sphere v vv) (sphere u uu) Bp bx xy
  -- The compact shift is 1 + x² = x(x+y), with |x|² = 1.
  obtain ⟨b,aa,_⟩ := am_total w (am_closed w mm uu.1) a
  obtain ⟨t,db,_⟩ := am_total w (an_sum_axis w (ad_axis w BC) (ad_axis w (am_reverse w BC)) tr) b
  have sum := trace_two_cube_sum w half quarter two da BC tr bx cy aa db
  obtain ⟨s,nt,small⟩ := trace_two_small w pm half mm quarter two da aa db
  obtain ⟨r,xx,_⟩ := am_total w rx x
  obtain ⟨z,xt,_⟩ := am_total w rx t
  have shift := an_swap w (ag_distrib w sum xx xy xt)
  have rz := am_closed w xt (an_sum_axis w rx (ad_axis w (am_reverse w xy)) sum)
  obtain ⟨k,zk,_⟩ := denominator_cube w rz
  have hit : K x y k := by
    obtain ⟨c,zz,zc⟩ := zk
    exact (kc _ _ _).mpr ⟨r,hs_pair_product w star xx,z,c,shift,zz,zc⟩
  refine ⟨k,⟨x,y,.inl ⟨x,y,hx,hy,hit⟩,fun _ ax ay => .inl ⟨x,y,ax,ay,hit⟩⟩,?_⟩
  obtain ⟨_,i,zi,mul⟩ := scalar_norm w (cube_input w zk).1
  have eq := ap_unique w (hs_pair_product w (am_star_rev w zi) mul)
    (aq_norm w (norm_pair_axis w nt) xt star xy am_one_left)
  have nz : NormAt Q e o z s := ⟨i,zi,am_move w mul am_refl am_refl eq⟩
  have exclude : ∀ {u v}, rball Q e o u → rball Q e o v → L u v k → False :=
    fun bu bv out => trace_two_no_partner w half quarter two zk nz small bu bv
      ((lp _ _ _).mp out)
  intro A single
  rcases single.2 (SameRow Q A) am_refl am_refl with
    ⟨i,j,Ai,Aj,out⟩|⟨i,j,mi,mj,out⟩
  · have diag := (kc _ _ _).mpr
      ((ac_move w (am_rev Ai) (am_rev Aj) am_refl).1 ((kc _ _ _).mp out))
    obtain ⟨i,mi,ii⟩ := thermal_matched_row w kc lp (U':=SameRow Q A) am_refl diag
    exact exclude mi.1 mi.1 ii
  exact exclude mi.1 mj.1 out

#print axioms trace_two_label

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
