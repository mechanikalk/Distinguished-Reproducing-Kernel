import BSpMix

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop} {F : X → X → Prop}
variable {e o f n l k c H N i a b : X}

/-- An early prefix costs at most n times H because its gap never exceeds n.
    Every later prefix costs at most l times its actual gap. The number of
    early charges stays within both the cutoff and the current endpoint. -/
theorem bsp_cost (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (hl : rc_count Q e o l) (hk : rc_count Q e o k)
    (hc : rc_count Q e o c) (hH : rc_count Q e o H) (cost : am_mul Q e o n H N)
    (early : ∀ d s y, rc_count Q e o d → Within Q e o d c →
      BOScan Q e o (BSpSlice Q e o F l) o d s → am_mul Q e o k s y → Box Q e o y H)
    (late : ∀ d s y, rc_count Q e o d → ¬ SameRow Q d o → Within Q e o c d → Within Q e o d n →
      BOScan Q e o (BSpSlice Q e o F l) o d s → am_mul Q e o k s y → Box Q e o y l)
    (mix : BSpMix Q e o F n l i a b) :
    ∃ v x y z t, rc_count Q e o v ∧ Within Q e o v i ∧ Within Q e o v c ∧
      am_mul Q e o k b x ∧ am_mul Q e o l a y ∧ am_mul Q e o v N z ∧
      IntrinsicSum Q y z t ∧ Box Q e o x t := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  have hN := count_mul w hn hH cost
  have rk := cd_axis w hk
  have rl := cd_axis w hl
  refine mix (fun j a b => ∃ v x y z t,
    rc_count Q e o v ∧ Within Q e o v j ∧ Within Q e o v c ∧
    am_mul Q e o k b x ∧ am_mul Q e o l a y ∧ am_mul Q e o v N z ∧
    IntrinsicSum Q y z t ∧ Box Q e o x t) ?_ ?_
  · intro j a b jo ao bo
    exact ⟨o,o,o,o,o,rc_null am_refl,
      ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev jo)⟩,⟨c,hc,(zero c).1⟩,
      am_move w (am_zero_right w rk) am_refl (am_rev bo) am_refl,
      am_move w (am_zero_right w rl) am_refl (am_rev ao) am_refl,
      am_zero_left,(zero o).1,be_self w (rc_null am_refl)⟩
  rintro j d a b s r u A B hj ⟨v,x,y,z,t,hv,vj,vc,kb,la,vN,yz,old⟩
    jd dn scan _ _ hr rn rs ar bu
  have hd := rc_succ hj jd
  obtain ⟨q,ks,_⟩ := am_total w rk s
  obtain ⟨p,hp,lr⟩ := cd_mul w hl hr
  obtain ⟨h,ku,_⟩ := am_total w rk u
  obtain ⟨X',kB,_⟩ := am_total w rk B
  obtain ⟨Y,lA,_⟩ := am_total w rl A
  have rq := packet_commute w ks rs ku
  have xh := ag_distrib w bu kb ku kB
  have yp := ag_distrib w ar la lr lA
  obtain ⟨g,hg,dg|cg⟩ := rc_distance w hd hc
  · have dc : Within Q e o d c := ⟨g,hg,dg⟩
    have inc := bq_box_mul w (show Box Q e o r n from ⟨r,hr,rn,.inl am_refl⟩)
      (early d s q hd dc scan ks) rq cost
    obtain ⟨V,ve⟩ := plus v e
    have hV := rc_succ hv ve
    obtain ⟨m,hm,vm⟩ := vj
    have Vd : Within Q e o V d := ⟨m,hm,bp_swap w vm jd ve⟩
    obtain ⟨Z,_,VN⟩ := cd_mul w hV hN
    have zN := ad_right w grp ve vN am_one_left VN
    obtain ⟨u',pN⟩ := plus p N
    obtain ⟨T,tu⟩ := plus t u'
    exact ⟨V,X',Y,Z,T,hV,Vd,within_trans w Vd dc,kB,lA,VN,bp_grid w yz pN tu yp zN,
      be_plus w old (be_extent w ⟨p,hp,an_swap w pN⟩ inc) xh tu⟩
  have inc := bq_box_mul w (be_self w hr)
    (late d s q hd (roc_live w hj jd) ⟨g,hg,cg⟩ dn scan ks) rq (aq_comm w lr (cd_axis w hr))
  obtain ⟨T,tp⟩ := plus t p
  exact ⟨v,X',Y,z,T,hv,within_trans w vj ⟨e,count_one w,jd⟩,vc,kB,lA,vN,
    bp_swap w yz tp yp,be_plus w old inc xh tp⟩

#print axioms bsp_cost
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
