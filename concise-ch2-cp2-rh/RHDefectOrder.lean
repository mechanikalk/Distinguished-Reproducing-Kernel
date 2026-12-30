import RHDefectProjection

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

variable {K L : X → X → X → Prop} {g h : X}
variable {A B C E F G H I J S T U V W Y Z : X}


/-- H is positive and (1-2t)H=2. These equations use the same unit
    as the two compact quadrance calculations. -/
def DefectScale (Q : X → X → Prop) (e o t H : X) : Prop :=
  Aligned Q e t ∧ ro_real_square Q e o H ∧
  ∃ d q i, IntrinsicSum Q d t q ∧ IntrinsicSum Q q t e ∧
    IntrinsicSum Q e e i ∧ am_mul Q e o d H i

/-- With W=HJ the scaled equations give twice (J+tW) equal to W. -/
theorem defect_half (w : rw_marked Q e o f M D P)
    (scale : DefectScale Q e o t H) (prod : am_mul Q e o H J W)
    (tm : am_mul Q e o t W a) (ja : IntrinsicSum Q J a b) :
    IntrinsicSum Q b b W := by
  obtain ⟨_,_,d,_,i,dt,qt,ee,di⟩ := scale
  have group := an_group w
  obtain ⟨_,dw,_⟩ := am_total w (ad_axis w di) W
  obtain ⟨_,qw,_⟩ := am_total w (az_diff_axis w (ad_axis w tm) am_unit (an_swap w qt)) W
  have jj := ad_right w group ee am_one_left am_one_left (am_compose w di prod dw)
  obtain ⟨_,aa⟩ := group.reversible.toProbeSum.total a a
  have total := az_rotate w (ad_right w group dt dw tm qw) aa
    (ad_right w group qt qw tm am_one_left)
  exact raq_medial w jj aa ja ja total

theorem scale_live (w : rw_marked Q e o f M D P) (scale : DefectScale Q e o t H) :
    ¬ SameRow Q H o := by
  obtain ⟨_,_,_,_,_,_,_,ee,di⟩ := scale
  intro zero
  exact am_one_live w (ri_half_unique w ee
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1 ((am_zero w di).mpr (.inr zero)))

/-- The difference of the two normalized energies is exactly their
    product times the difference of the polar minima. -/
theorem defect_order (w : rw_marked Q e o f M D P)
    (first : DefectScale Q e o t H) (second : DefectScale Q e o s J) :
    (∃ W g k, am_mul Q e o H J W ∧ IntrinsicSum Q t g s ∧
      am_mul Q e o g W k ∧ IntrinsicSum Q H k J) ∧
    ((∃ k, IntrinsicSum Q H k J ∧ ro_real_square Q e o k) ↔
      ∃ g, IntrinsicSum Q t g s ∧ ro_real_square Q e o g) := by
  have group := an_group w
  have sum := group.reversible.toProbeSum.total
  have rh := am_star_axis w (ro_self w first.2.1)
  have rj := am_star_axis w (ro_self w second.2.1)
  obtain ⟨W,hj,_⟩ := am_total w rh J
  have pos := ro_product w first.2.1 second.2.1 hj
  have nw := aq_live w hj (scale_live w first) (scale_live w second)
  obtain ⟨a,ta,_⟩ := am_total w first.1 W
  obtain ⟨c,sc,_⟩ := am_total w second.1 W
  obtain ⟨_,ja⟩ := sum J a
  obtain ⟨_,hc⟩ := sum H c
  have eq := ri_half_unique w (defect_half w first hj ta ja)
    (defect_half w second (aq_comm w hj rj) sc hc) am_refl
  obtain ⟨g,tg⟩ := group.reversible.onto t s
  obtain ⟨k,gk,_⟩ := am_total w (az_diff_axis w first.1 second.1 tg) W
  have ak := ad_right w group tg ta gk sc
  obtain ⟨_,kh⟩ := sum k H
  have jk := group.cancel (an_swap w ja) (az_rotate w ak kh (an_swap w hc)) eq
  have hk := an_swap w ((ag_rows w am_refl am_refl (am_rev jk)).mp kh)
  refine ⟨⟨W,g,k,hj,tg,gk,hk⟩,?_,?_⟩
  · rintro ⟨_,add,sq⟩
    exact ⟨g,tg,ro_quot w pos (ro_transport w sq (group.cancel add hk am_refl)) nw gk⟩
  rintro ⟨_,add,sq⟩
  exact ⟨k,hk,ro_product w (ro_transport w sq (group.cancel add tg am_refl)) pos gk⟩

#print axioms defect_half
#print axioms scale_live
#print axioms defect_order
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
