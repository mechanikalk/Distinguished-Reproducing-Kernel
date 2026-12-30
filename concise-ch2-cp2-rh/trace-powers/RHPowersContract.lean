import RHPowersPhase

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
variable {A B C E F G H I J N R T U V W Y Z : X}

variable {α β γ δ μ ν ξ η ρ σ : X}

/-- If N(p)=M² with M>0, then p+p*≤2M. The remainder
    is N(p−M)/M, so this needs no order on general scalars. -/
theorem powers_real_bound (w : rw_marked Q e o f M D P)
    (pm : ro_positive Q e o m) (mm : am_mul Q e o m m a)
    (pq : am_star Q e o p q) (pp : am_mul Q e o p q a)
    (sum : IntrinsicSum Q p q s) (dbl : IntrinsicSum Q m m t) :
    ∃ r, ro_real_square Q e o r ∧ IntrinsicSum Q s r t := by
  have group := an_group w
  have total := group.reversible.toProbeSum.total
  have rm := ad_axis w mm
  have sm := ro_self w pm.1
  obtain ⟨l,mp,_⟩ := am_total w rm p
  obtain ⟨j,mq,_⟩ := am_total w rm q
  obtain ⟨h,ms,_⟩ := am_total w rm s
  obtain ⟨k,mt,_⟩ := am_total w rm t
  obtain ⟨x,d,mx,xd,_⟩ := plane_distance w p m
  have hd := plane_gap w (hs_pair_product w (am_star_rev w pq) pp)
    (hs_pair_product w sm mm) mx xd (hs_pair_product w sm (aq_comm w mp (am_star_axis w pq)))
    (hs_pair_product w (am_star_rev w pq) mq)
    (ag_distrib w dbl mm mm mt) (ag_distrib w sum mp mq ms)
  obtain ⟨r,sr⟩ := group.reversible.onto s t
  obtain ⟨_,mr,_⟩ := am_total w rm r
  have rx := az_diff_axis w (am_star_axis w (ap_star_add w pq (am_star_rev w pq) sum
    (an_swap w sum))) (an_sum_axis w rm rm dbl) sr
  have md := am_move w mr am_refl am_refl (group.cancel (ag_distrib w sr ms mr mt) hd am_refl)
  exact ⟨r,ro_quot w pm.1 (ro_diag w xd) pm.2 (aq_comm w md rx),sr⟩

/-- The norm of the difference of lengths is bounded by that of
    the original difference. Both length witnesses come from square roots. -/
theorem powers_contract (w : rw_marked Q e o f M D P)
    (pa : ro_positive Q e o A) (pb : ro_positive Q e o B)
    (aa : am_mul Q e o A A a) (bb : am_mul Q e o B B b)
    (xa : NormAt Q e o x a) (yb : NormAt Q e o y b)
    (xd : IntrinsicSum Q x d y) (dn : NormAt Q e o d n)
    (ad : IntrinsicSum Q A δ B) (dd : am_mul Q e o δ δ h) :
    ∃ r, ro_real_square Q e o r ∧ IntrinsicSum Q h r n := by
  have group := an_group w
  have total := group.reversible.toProbeSum.total
  have sa := ro_self w pa.1
  have sb := ro_self w pb.1
  obtain ⟨M,ab,_⟩ := am_total w (ad_axis w aa) B
  have pm : ro_positive Q e o M := ⟨ro_product w pa.1 pb.1 ab,aq_live w ab pa.2 pb.2⟩
  obtain ⟨l,mm,_⟩ := am_total w (am_star_axis w (ro_self w pm.1)) M
  obtain ⟨p,yx,_⟩ := ap_total w y x
  obtain ⟨q,xy,_⟩ := ap_total w x y
  have prod := aq_quad w ab ab aa bb mm
  have pp := axis_product w yb xa yx xy (aq_comm w prod (am_closed w bb (ad_axis w bb)))
  obtain ⟨s,pq⟩ := total p q
  obtain ⟨t,dbl⟩ := total M M
  obtain ⟨u,ba⟩ := total b a
  obtain ⟨r,pr,sr⟩ := powers_real_bound w pm mm (aq_star w yx xy) pp pq dbl
  have sn := plane_gap w (norm_pair_axis w yb) (norm_pair_axis w xa) xd (norm_pair_axis w dn)
    yx xy ba pq
  have th := plane_gap w (hs_pair_product w sb bb) (hs_pair_product w sa aa) ad
    (hs_pair_product w (ro_difference w sa sb ad) dd)
    (hs_pair_product w sa (aq_comm w ab (ad_axis w bb))) (hs_pair_product w sb ab) ba dbl
  obtain ⟨_,rh⟩ := total r h
  exact ⟨r,pr,an_swap w ((ag_rows w am_refl am_refl
    (group.cancel (az_rotate w sr rh th) sn am_refl)).mp rh)⟩

#print axioms powers_real_bound
#print axioms powers_contract
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
