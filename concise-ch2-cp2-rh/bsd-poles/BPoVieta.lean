import BCnReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f b d g h i j k m r s t u v x y z A B U V : X}

/-- At distinct positions x and z the slope times the sum of ordinates
    reads x² + z(x+z) + A. Expanding the same reading along the line
    leaves xy + (x+y)z + 2mb after cancelling the common terms. -/
theorem bpo_vieta_middle (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (pt : BUPoint Q e o A B x U) (other : BUPoint Q e o A B z V)
    (ne : ¬ SameRow Q x z)
    (mx : am_mul Q e o m x d) (db : IntrinsicSum Q d b U)
    (mz : am_mul Q e o m z k) (kb : IntrinsicSum Q k b V)
    (xy : IntrinsicSum Q x y s) (sum : IntrinsicSum Q s z t)
    (mm : am_mul Q e o m m t) (prod : am_mul Q e o x y r)
    (sz : am_mul Q e o s z u) (mb : am_mul Q e o m b v)
    (ru : IntrinsicSum Q r u h) (vv : IntrinsicSum Q v v g) :
    IntrinsicSum Q h g A := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have rx := ad_axis w prod
  have rs := ad_axis w sz
  have rm := ad_axis w mm
  have lx : BPLineAt Q e o o m b x U := ⟨x,d,(rc_add_zero w am_refl).mpr am_refl,mx,db⟩
  have lz : BPLineAt Q e o o m b z V := ⟨z,k,(rc_add_zero w am_refl).mpr am_refl,mz,kb⟩
  obtain ⟨q,form⟩ := bcu_quot w rx (zr_axis w other.1) A
  obtain ⟨W,UV⟩ := plus U V
  have mW := (bcu_quot_test w hA hB pt other.1 other.2.1 lx lz form UV).1 ne other
  obtain ⟨a,l,p,c,xx,xz,zl,pa,cA⟩ := form
  obtain ⟨L,ml,_⟩ := am_total w rm l
  obtain ⟨T,mL,_⟩ := am_total w rm L
  obtain ⟨n,bb⟩ := plus b b
  obtain ⟨_,mn,_⟩ := am_total w rm n
  have Ln := bp_grid w db kb UV (ag_distrib w xz mx mz ml) bb
  have mg := am_move w mn am_refl am_refl (grp.single (ag_distrib w bb mb mb mn) vv)
  have Tg := ag_distrib w Ln mL mg mW
  obtain ⟨_,xs,_⟩ := am_total w rx s
  obtain ⟨_,sl,_⟩ := am_total w rs l
  have ah := az_rotate w (ag_distrib w xy xx prod xs) ru
    (ag_distrib w xz (aq_comm w xs rs) sz sl)
  have ch := bp_swap w ah (ad_right w grp sum sl zl (am_compose w mm ml mL)) (an_swap w pa)
  obtain ⟨_,hg⟩ := plus h g
  exact (ag_rows w am_refl am_refl (grp.cancel (az_rotate w ch hg Tg) cA am_refl)).mp hg

/-- Substituting the preceding comparison at x gives
    x³ + Ax = (mx)² + 2(mx)b + xyz. The square of the ordinate
    contains the same first two terms, even when x is zero. -/
theorem bpo_vieta_constant (w : rw_marked Q e o f M D P)
    (pt : BUPoint Q e o A B x U) (mx : am_mul Q e o m x d) (db : IntrinsicSum Q d b U)
    (xy : IntrinsicSum Q x y s) (sum : IntrinsicSum Q s z t)
    (mm : am_mul Q e o m m t) (prod : am_mul Q e o x y r)
    (sz : am_mul Q e o s z u) (mb : am_mul Q e o m b v)
    (ru : IntrinsicSum Q r u h) (vv : IntrinsicSum Q v v g) (hg : IntrinsicSum Q h g A)
    (rz : am_mul Q e o r z i) (bb : am_mul Q e o b b j) : IntrinsicSum Q i B j := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have rx := ad_axis w prod
  have ry := az_diff_axis w rx (ad_axis w sz) xy
  obtain ⟨R,p,S,H,Y,⟨a,xx,xa⟩,Ax,Rp,SB,UU,Yo⟩ := pt.2.2
  obtain ⟨_,xs,_⟩ := am_total w rx s
  obtain ⟨_,xz,_⟩ := am_total w rx z
  obtain ⟨N,yz,_⟩ := am_total w ry z
  obtain ⟨T,xt,_⟩ := am_total w rx t
  obtain ⟨K,ah⟩ := plus a h
  have lu := defect_assoc w (ag_distrib w xy xx prod xs) ru ah
  have TN := defect_assoc w (ag_distrib w sum xs xz xt) (ad_right w grp xy xz yz sz) lu
  have xm := aq_comm w mx rx
  obtain ⟨E,dd,_⟩ := am_total w (am_closed w mx rx) d
  obtain ⟨_,xK,_⟩ := am_total w rx K
  obtain ⟨_,xh,_⟩ := am_total w rx h
  obtain ⟨C,xg,_⟩ := am_total w rx g
  have Ei := ag_distrib w TN (bhc_assoc w xx xt (aq_quad w xm xm xx mm dd))
    (bhc_assoc w prod yz rz) xK
  have KC := defect_assoc w (ag_distrib w ah xa xh xK)
    (ag_distrib w hg xh xg (aq_comm w Ax rx)) Rp
  obtain ⟨_,EC⟩ := plus E C
  have ci := bp_swap w Ei KC EC
  obtain ⟨_,cross,_⟩ := am_total w (ad_axis w dd) b
  have xv := bhc_assoc w xm mb cross
  obtain ⟨_,Ej⟩ := plus E j
  have cj := bp_swap w Ej ((bs_expand w dd bb cross db Ej (ag_distrib w vv xv xv xg)).mp UU) EC
  obtain ⟨_,iB⟩ := plus i B
  have eq := grp.cancel (az_rotate w ci iB SB) cj (am_rev ((rc_add_zero w am_refl).mp Yo))
  exact (ag_rows w am_refl am_refl eq).mp iB

/-- The same slope and intercept of the given line determine all
    three symmetric readings, including a repeated middle position. -/
theorem bpo_vieta (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (line : BULine Q e o A B x y z) (ne : ¬ SameRow Q x z) :
    ∃ m b s t r u v h g i j, ZRational Q e o m ∧ ZRational Q e o b ∧
      IntrinsicSum Q x y s ∧ IntrinsicSum Q s z t ∧ am_mul Q e o m m t ∧
      am_mul Q e o x y r ∧ am_mul Q e o s z u ∧ am_mul Q e o m b v ∧
      IntrinsicSum Q r u h ∧ IntrinsicSum Q v v g ∧ IntrinsicSum Q h g A ∧
      am_mul Q e o r z i ∧ am_mul Q e o b b j ∧ IntrinsicSum Q i B j := by
  obtain ⟨m,b,s,t,rm,rb,⟨U,d,pt,mx,db⟩,⟨_,_,mid,_⟩,⟨V,k,other,mz,kb⟩,xy,sum,mm⟩ := line
  have plus := (an_group w).reversible.toProbeSum.total
  have ry := zr_axis w mid.1
  obtain ⟨r,prod,_⟩ := am_total w (zr_axis w pt.1) y
  obtain ⟨u,sz,_⟩ := am_total w (an_sum_axis w (ad_axis w prod) ry xy) z
  obtain ⟨v,mb,_⟩ := am_total w (ad_axis w mm) b
  obtain ⟨h,ru⟩ := plus r u
  obtain ⟨g,vv⟩ := plus v v
  have hg := bpo_vieta_middle w hA hB pt other ne mx db mz kb xy sum mm prod sz mb ru vv
  obtain ⟨i,rz,_⟩ := am_total w (am_closed w prod ry) z
  obtain ⟨j,bb,_⟩ := am_total w (zr_axis w rb) b
  exact ⟨m,b,s,t,r,u,v,h,g,i,j,rm,rb,xy,sum,mm,prod,sz,mb,ru,vv,hg,rz,bb,
    bpo_vieta_constant w pt mx db xy sum mm prod sz mb ru vv hg rz bb⟩

#print axioms bpo_vieta_middle
#print axioms bpo_vieta_constant
#print axioms bpo_vieta
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
