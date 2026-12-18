import RHGapPair

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}
variable {A B C E F G H I J U V W Y Z : X}

/-- The actual weights have W≥k and M≥m=N(v). In particular their
    product exceeds km by a nonnegative amount, also constructed here. -/
theorem gap_weights (w : rw_marked Q e o f M D P)
    (pk : ro_positive Q e o k) (vv : ap_value Q e o v v m) (zm : am_mul Q e o z m p)
    (ep : IntrinsicSum Q k p a) (ac : IntrinsicSum Q a c b) (hc : WorkCone Q e o z c) :
    ∃ W U F G y i H l, ro_positive Q e o W ∧ ro_real_square Q e o U ∧
      ro_real_square Q e o F ∧ ro_real_square Q e o G ∧
      IntrinsicSum Q k F W ∧ IntrinsicSum Q m G U ∧ am_mul Q e o z U y ∧
      IntrinsicSum Q W y b ∧ am_mul Q e o W U i ∧
      am_mul Q e o k m H ∧ ro_real_square Q e o l ∧ IntrinsicSum Q H l i := by
  obtain ⟨F,G,t,pf,pg,zg,ft⟩ := hc
  have group := an_group w
  have total := group.reversible.toProbeSum.total
  obtain ⟨W,ef⟩ := total k F
  obtain ⟨U,mg⟩ := total m G
  have pw := ro_rise w pf pk (an_swap w ef)
  have pu := ro_add w (ro_diag w vv) pg mg
  obtain ⟨y,zu,_⟩ := am_total w (ad_axis w zm) U
  have wy := raq_medial w ep ft ef (ag_distrib w mg zm zg zu) ac
  obtain ⟨i,wu,_⟩ := am_total w (am_star_axis w (ro_self w pw.1)) U
  obtain ⟨j,fu,_⟩ := am_total w (am_star_axis w (ro_self w pf)) U
  have rk := am_star_axis w (ro_self w pk.1)
  obtain ⟨H,km,_⟩ := am_total w rk m
  obtain ⟨T,kg,_⟩ := am_total w rk G
  obtain ⟨V,ku,_⟩ := am_total w rk U
  obtain ⟨l,gj⟩ := total T j
  exact ⟨W,U,F,G,y,i,H,l,pw,pu,pf,pg,ef,mg,zu,wy,wu,km,
    ro_add w (ro_product w pk.1 pg kg) (ro_product w pf pu fu) gj,
    az_rotate w (ag_distrib w mg km kg ku) gj (ad_right w group ef ku fu wu)⟩

/-- N(t v*) = N(t) N(v), with the product on the right evaluated
    using the row of the pairing, independently of its name. -/
theorem gap_product (w : rw_marked Q e o f M D P)
    (rv : Aligned Q e v) (tt : NormAt Q e o t a) (vv : ap_value Q e o v v m)
    (tv : ap_value Q e o t v b) (nb : NormAt Q e o b h) : am_mul Q e o a m h := by
  obtain ⟨_,⟨x,vx,vm⟩⟩ := scalar_norm w rv
  have vm' : NormAt Q e o v m :=
    ⟨x,vx,am_move w vm am_refl am_refl (ap_unique w (norm_pair_axis w ⟨x,vx,vm⟩) vv)⟩
  obtain ⟨u,vt,_⟩ := ap_total w v t
  obtain ⟨_,bb',bh⟩ := nb
  obtain ⟨_,am,_⟩ := am_total w (norm_aligned w tt) m
  have same := am_congr w (axis_product w tt vm' tv vt am) bh am_refl
    (am_star_congr w (aq_star w tv vt) bb' am_refl)
  exact am_move w am am_refl am_refl same

/-- Cancel m from T m = q + (km+l) R, retaining the actual remainder.
    This calculation uses cancellation only on a nonzero row. -/
theorem gap_cancel (w : rw_marked Q e o f M D P)
    (pm : ro_positive Q e o m) (pr : ro_real_square Q e o r)
    (pl : ro_real_square Q e o l) (pq : ro_real_square Q e o q)
    (km : am_mul Q e o k m H) (kr : am_mul Q e o k r E)
    (ml : IntrinsicSum Q H l i) (ir : am_mul Q e o i r j)
    (tm : am_mul Q e o t m h) (qj : IntrinsicSum Q q j h) :
    ∃ y, ro_real_square Q e o y ∧ IntrinsicSum Q E y t := by
  have group := an_group w
  have rm := am_star_axis w (ro_self w pm.1)
  obtain ⟨a,hr,_⟩ := am_total w (am_closed w km rm) r
  obtain ⟨_,me,_⟩ := am_total w rm E
  have ma := am_move w me am_refl am_refl
    (am_rev (am_assoc w (aq_comm w km rm) kr hr me))
  obtain ⟨b,lr,_⟩ := am_total w (am_star_axis w (ro_self w pl)) r
  have ab := ad_right w group ml hr lr ir
  obtain ⟨u,bq⟩ := group.reversible.toProbeSum.total b q
  have au := az_rotate w ab bq (an_swap w qj)
  obtain ⟨y,ry⟩ := group.reversible.onto E t
  have rr := am_closed w kr (am_star_axis w (ro_self w pr))
  obtain ⟨_,ym,_⟩ := am_total w (az_diff_axis w rr (ad_axis w tm) ry) m
  have ay := ad_right w group ry (aq_comm w ma rr) ym tm
  exact ⟨y,ro_quot w pm.1 (ro_add w (ro_product w pl pr lr) pq bq) pm.2
    (am_move w ym am_refl am_refl (group.cancel ay au am_refl)),ry⟩

#print axioms gap_weights
#print axioms gap_product
#print axioms gap_cancel
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
