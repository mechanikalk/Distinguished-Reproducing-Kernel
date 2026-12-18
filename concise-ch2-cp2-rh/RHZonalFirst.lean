import RHZonalLabel
import RHZonalSequence

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d s p q l x r : X}

/-- For any label l, the first step from 1 only needs 2x = r and l+r = 0. -/
theorem zonal_linear_step (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e a) (rx : Aligned Q e x)
    (neg : IntrinsicSum Q l r o) (ax : am_mul Q e o a x r) :
    ZStep Q e o l o e e x := by
  have rr := am_closed w ax rx
  have step := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  exact ⟨a,o,r,r,a,step,two,am_zero_left,neg,am_one_right w rr,am_one_left,ax⟩

/-- The indices are 0, 1, a = 2. The corresponding labels are 0, b = 3,
    p = 8. Coefficients are specified by exact products and sums. -/
def ZonalFirstAt (Q : X → X → Prop) (e o a b c p q : X) :=
  ZLabel Q e o o o ∧ ZLabel Q e o e b ∧ ZLabel Q e o a p ∧
  ZCoeff Q e o o o e ∧ ZCoeff Q e o b o e ∧ ZCoeff Q e o p o e ∧
  ∃ x y z r, ZCoeff Q e o b e x ∧ am_mul Q e o a x r ∧ IntrinsicSum Q r b o ∧
    ZCoeff Q e o p e y ∧ IntrinsicSum Q y c o ∧
    ZCoeff Q e o p a z ∧ am_mul Q e o b z q

/-- At degree one solve 2x = −3. At degree two the first step gives
    y = −4, then the second step reads 6z = (−5)(−4) = 2·10. -/
theorem zonal_first_at (w : rw_marked Q e o f M D P)
    (h : SixCounts Q e a b c d s) (eight : IntrinsicSum Q c c p) (ten : IntrinsicSum Q d d q) :
    ZonalFirstAt Q e o a b c p q := by
  have g := an_group w
  have zero := g.reversible.toProbeSum.zero g.origin
  obtain ⟨ha,hb,_,_,ab,_⟩ := six_ranks w h
  obtain ⟨two,three,four,five,_⟩ := h
  have ra := am_star_axis w (rc_self w ha)
  have rb := am_star_axis w (rc_self w hb)
  have rc := an_sum_axis w rb am_unit four
  have rd := an_sum_axis w rc am_unit five
  have rq := an_sum_axis w rd rd ten
  refine ⟨⟨e,a,(zero e).1,two,am_zero_left⟩,⟨a,b,two,three,am_one_left⟩,
    ⟨b,c,three,four,(ri_double w two).mpr eight⟩,zcoeff_first,zcoeff_first,zcoeff_first,?_⟩
  obtain ⟨r,br⟩ := g.reversible.onto b o
  obtain ⟨x,xa⟩ := ap_divide w ra (az_diff_axis w rb (am_null w) br) (ri_two_live w two)
  have ax := aq_comm w xa ra
  have first := zcoeff_next (rc_null am_refl) (ad_axis w xa) zcoeff_first
    (zonal_linear_step w two (ad_axis w xa) br ax)
  obtain ⟨y,cy⟩ := g.reversible.onto c o
  have ry := az_diff_axis w rc (am_null w) cy
  obtain ⟨_,yy⟩ := g.reversible.toProbeSum.total y y
  have second := zcoeff_next (rc_null am_refl) ry zcoeff_first
    (zonal_linear_step w two ry (raq_neg_add w cy cy eight yy) ((ri_double w two).mpr yy))
  obtain ⟨z,zb⟩ := ap_divide w rb rq (roc_live w ha three)
  have bz := aq_comm w zb rb
  obtain ⟨k,dk⟩ := g.reversible.onto d o
  have pk := ro_back w (az_rotate w four (an_swap w five) eight) dk
  obtain ⟨u,aq,_⟩ := am_total w ra q
  have aa := (ri_double w two).mpr (az_rotate w three two four)
  have dc := aq_comm w (am_compose w aa ((ri_double w two).mpr ten) aq) rd
  obtain ⟨_,en⟩ := g.reversible.onto e o
  have ky := aq_quad w (sign_unit w en) dc (sign_mul w en dk) (sign_mul w en cy) am_one_left
  have step : ZStep Q e o p e a y z :=
    ⟨b,b,k,u,s,two,three,am_one_left,pk,ky,ab,am_compose w ab bz aq⟩
  exact ⟨x,y,z,r,first,ax,an_swap w br,second,an_swap w cy,
    zcoeff_next (count_one w) (ad_axis w zb) second step,bz⟩

def ZonalFirst (Q : X → X → Prop) (e o : X) :=
  ∃ a b c d s p q, SixCounts Q e a b c d s ∧ IntrinsicSum Q c c p ∧
    IntrinsicSum Q d d q ∧ ZonalFirstAt Q e o a b c p q

theorem zonal_first (w : rw_marked Q e o f M D P) : ZonalFirst Q e o := by
  obtain ⟨a,b,c,d,s,h⟩ := six_counts w
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨p,eight⟩ := add c c
  obtain ⟨q,ten⟩ := add d d
  exact ⟨a,b,c,d,s,p,q,h,eight,ten,zonal_first_at w h eight ten⟩

#print axioms zonal_linear_step
#print axioms ZonalFirstAt
#print axioms zonal_first_at
#print axioms ZonalFirst
#print axioms zonal_first
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
