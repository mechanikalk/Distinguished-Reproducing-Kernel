import RHGapReturn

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

/-- b is the positive root of two, a=b−1, and c=a². -/
def RadiusScale (Q : X → X → Prop) (e o a b c m : X) : Prop :=
  IntrinsicSum Q e e m ∧ IntrinsicSum Q e a b ∧ am_mul Q e o b b m ∧
  am_mul Q e o a a c ∧ ro_positive Q e o a ∧ ro_positive Q e o b ∧ ro_positive Q e o c

theorem radius_scale (w : rw_marked Q e o f M D P) :
    ∃ a b c m, RadiusScale Q e o a b c m := by
  have group := an_group w
  have total := group.reversible.toProbeSum.total
  obtain ⟨m,ee⟩ := total e e
  have pm := ro_rise w (ro_unit w).1 (ro_unit w) ee
  have pos : ∃ b, ro_positive Q e o b ∧ am_mul Q e o b b m := by
    obtain ⟨t,st,tt⟩ := pm.1
    rcases ro_trichotomy w st with z|p|⟨b,p,tb⟩
    · exact False.elim (pm.2 ((am_zero w tt).mpr (.inl z)))
    · exact ⟨t,p,tt⟩
    have rt := ad_axis w tt
    have neg : hs_sign Q o false t b := tb
    exact ⟨b,p,signed_product_cancel w rt rt tt neg neg⟩
  obtain ⟨b,pb,bb⟩ := pos
  have rb := ad_axis w bb
  obtain ⟨a,ea⟩ := group.reversible.onto e b
  have ra := az_diff_axis w am_unit rb ea
  obtain ⟨k,ba,_⟩ := am_total w rb a
  have bk := ag_distrib w ea (am_one_right w rb) ba bb
  obtain ⟨l,ak⟩ := total a k
  have le' := group.cancel (az_rotate w ea ak bk) ee am_refl
  obtain ⟨t,eb⟩ := total e b
  have pt := ro_rise w (ro_unit w).1 pb eb
  obtain ⟨_,at',_⟩ := am_total w ra t
  have at1 := am_move w at' am_refl am_refl (am_trans
    (group.single (ag_distrib w eb (am_one_right w ra) (aq_comm w ba ra) at') ak) le')
  have pa : ro_positive Q e o a := ⟨ro_quot w pt.1 (ro_unit w).1 pt.2 at1,
    fun h => am_one_live w ((am_zero w at1).mpr (.inl h))⟩
  obtain ⟨c,aa,_⟩ := am_total w ra a
  exact ⟨a,b,c,m,ee,ea,bb,aa,pa,pb,ro_product w pa.1 pa.1 aa,aq_live w aa pa.2 pa.2⟩

/-- An edge norm cannot be one. A Gaussian element of norm one
    would be a unit, contradicting the recovered prime test. -/
theorem radius_count (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e m) (edge : ReadingEdge Q e o S K L q s n) :
    ro_positive Q e o n ∧ (∃ r, ro_real_square Q e o r ∧ IntrinsicSum Q m r n) ∧
    ∃ p, PrimeEquation Q e o i p ∧ am_mul Q e o p q s ∧ NormAt Q e o p n := by
  obtain ⟨pos,_,p,hp,pq,pn⟩ := gap_count w hi eq k' l' edge
  refine ⟨pos,?_,p,hp,pq,pn⟩
  obtain ⟨_,pt,ct⟩ := gaussian_norm w hi hp.1
  obtain ⟨j,hj,je⟩ := (rc_cases (count_move w ct (norm_unique w pt pn))).resolve_left pos.2
  rcases rc_cases hj with jo|⟨r,hr,re⟩
  · have en := (rc_add_zero w jo).mp (an_swap w je)
    obtain ⟨x,sx,px⟩ := pn
    exact False.elim (hp.2.2.1 ((associate_unit w).mpr ((unit_iff_norm w hi hp.1).mpr
      ⟨x,sx,am_move w px am_refl am_refl (am_rev en)⟩)))
  exact ⟨r,roc_nonnegative w hr,an_swap w (az_rotate w re two je)⟩

#print axioms RadiusScale
#print axioms radius_scale
#print axioms radius_count
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
