import RRProbe
import RHSixUnit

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

/-- Away from the midpoint, complementary rows have equal cubes
    precisely at the two roots with sum and product one. -/
theorem rr_probe_equal_cubes (w : rw_marked Q e o f M D P)
    (rs : Aligned Q e s) (st : IntrinsicSum Q s t e) (ne : ¬ SameRow Q s t) :
    (∃ n, hs_cube Q e o s n ∧ hs_cube Q e o t n) ↔ SixthPair Q e o s t := by
  constructor
  · rintro ⟨n,sn,tn⟩
    obtain ⟨p,sp,_⟩ := am_total w rs t
    have ep := hs_equal_cubes w sn tn ne am_refl st sp
    exact ⟨az_diff_axis w rs am_unit st,st,am_move w sp am_refl am_refl
      (am_congr w ep am_one_left am_refl am_refl)⟩
  intro pair
  obtain ⟨n,en⟩ := (an_group w).reversible.onto e o
  exact ⟨n,sixth_cube w pair en,sixth_cube w (sixth_reverse w pair) en⟩

/-- The exceptional product st=1 is equivalently (s−t)²=−3.
    The last three sums give the internal meaning of −3. -/
theorem rr_probe_shift (w : rw_marked Q e o f M D P)
    (rs : Aligned Q e s) (st : IntrinsicSum Q s t e)
    (td : IntrinsicSum Q t d s) (ee : IntrinsicSum Q e e a)
    (ae : IntrinsicSum Q a e b) (bz : IntrinsicSum Q b z o) :
    am_mul Q e o d d z ↔ SixthPair Q e o s t := by
  have g := an_group w
  obtain ⟨n,en⟩ := g.reversible.onto e o
  obtain ⟨m,nn⟩ := g.reversible.toProbeSum.total n n
  obtain ⟨j,mm⟩ := g.reversible.toProbeSum.total m m
  obtain ⟨y,je⟩ := g.reversible.toProbeSum.total j e
  have my := az_rotate w mm (ro_back w nn (an_swap w en)) je
  have yz := an_unique w (raq_neg_add w (raq_neg_add w en en ee nn) en ae my) bz
  constructor
  · intro dd
    obtain ⟨p,sp,_⟩ := am_total w rs t
    obtain ⟨u,pu⟩ := g.reversible.onto p o
    obtain ⟨v,uu⟩ := g.reversible.toProbeSum.total u u
    obtain ⟨k,vv⟩ := g.reversible.toProbeSum.total v v
    obtain ⟨x,ke⟩ := g.reversible.toProbeSum.total k e
    have dx := shift_square w st sp pu uu vv ke td
    have yx := am_trans yz (am_congr w dd dx am_refl am_refl)
    have jk := g.cancel (an_swap w je) (an_swap w ke) yx
    have nu := ri_half_unique w nn uu (ri_half_unique w mm vv jk)
    have pe := g.cancel (an_swap w pu)
      ((ag_rows w nu am_refl am_refl).mp (an_swap w en)) am_refl
    exact ⟨az_diff_axis w rs am_unit st,st,am_move w sp am_refl am_refl pe⟩
  intro pair
  exact am_move w (shift_square w st pair.2.2 en nn mm je td) am_refl am_refl yz

/-- Cancelling the common nonzero cube yields r³=1 for r=t/s. -/
theorem rr_probe_cube (w : rw_marked Q e o f M D P) (rs : Aligned Q e s)
    (mul : am_mul Q e o r s t) (sn : hs_cube Q e o s n)
    (tn : hs_cube Q e o t n) (nn : ¬ SameRow Q n o) : hs_cube Q e o r e := by
  obtain ⟨x,sx,xn⟩ := sn
  obtain ⟨y,ty,yn⟩ := tn
  have rr := ad_axis w mul
  obtain ⟨q,rq,_⟩ := am_total w rr r
  obtain ⟨c,rc,_⟩ := am_total w rr q
  have qx := aq_quad w mul mul rq sx ty
  have cn := aq_quad w mul qx rc xn yn
  have rn := am_closed w xn (am_closed w sx rs)
  have ce := (am_cancel w nn (aq_comm w cn rn) (am_one_right w rn)).mpr am_refl
  exact ⟨q,rq,am_move w rc am_refl am_refl ce⟩

/-- The critical midpoint and a distinct critical complementary pair
    exhibit the same cubed multiplier. At the latter pair separate
    probes can give unit answers but a common one cannot. -/
def RRProbeCollision (Q : X → X → Prop) (e o : X) : Prop :=
  ∃ s t r n d z a b, SixthPair Q e o s t ∧ ¬ SameRow Q s t ∧
    ¬ SameRow Q s o ∧ ¬ SameRow Q t o ∧ am_mul Q e o r s t ∧
    ¬ SameRow Q r e ∧ hs_cube Q e o r e ∧ NormAt Q e o r e ∧ Critical Q e o s ∧
    IntrinsicSum Q e n o ∧ hs_cube Q e o s n ∧ hs_cube Q e o t n ∧
    IntrinsicSum Q t d s ∧ am_mul Q e o d d z ∧ IntrinsicSum Q e e a ∧
    IntrinsicSum Q a e b ∧ IntrinsicSum Q b z o ∧
    (∃ p, ap_value Q e o s p e) ∧ (∃ q, ap_value Q e o t q e) ∧
    ¬ RRShared Q e o s t e e

theorem rr_probe_six (w : rw_marked Q e o f M D P) : RRProbeCollision Q e o := by
  obtain ⟨s,t,pair⟩ := sixth_pair w
  have st := pair.2.1
  have prod := pair.2.2
  have rs := ad_axis w prod
  have ns : ¬ SameRow Q s o := fun h => am_one_live w ((am_zero w prod).mpr (.inl h))
  have nt : ¬ SameRow Q t o := fun h => am_one_live w ((am_zero w prod).mpr (.inr h))
  have g := an_group w
  obtain ⟨a,ee⟩ := g.reversible.toProbeSum.total e e
  obtain ⟨b,ae⟩ := g.reversible.toProbeSum.total a e
  have nb := roc_live w (rc_succ (count_one w) ee) ae
  obtain ⟨z,bz⟩ := g.reversible.onto b o
  obtain ⟨d,td⟩ := g.reversible.onto t s
  have dd := (rr_probe_shift w rs st td ee ae bz).mpr pair
  have ne : ¬ SameRow Q s t := by
    intro h
    have dz := g.cancel td (g.reversible.toProbeSum.zero (ra_origin w) t).2 h
    exact nb ((rc_add_zero w ((am_zero w dd).mpr (.inl dz))).mp bz)
  obtain ⟨r,mul⟩ := ap_divide w rs pair.1 ns
  have nr : ¬ SameRow Q r e := fun re =>
    ne (am_congr w am_one_left mul (am_rev re) am_refl)
  obtain ⟨n,en⟩ := g.reversible.onto e o
  have nn : ¬ SameRow Q n o := fun h => am_one_live w ((rc_add_zero w h).mp en)
  have sn := sixth_cube w pair en
  have tn := sixth_cube w (sixth_reverse w pair) en
  have cube := rr_probe_cube w rs mul sn tn nn
  obtain ⟨u,_,ru,_⟩ := am_star_total w (ad_axis w mul)
  have norm : NormAt Q e o r e := ⟨u,ru,hs_cube_modulus w am_star_one ru
    ⟨e,am_one_left,am_one_left⟩ cube am_one_left⟩
  exact ⟨s,t,r,n,d,z,a,b,pair,ne,ns,nt,mul,nr,cube,norm,
    (rr_probe_critical w rs st ns mul).mp norm,en,sn,tn,td,dd,ee,ae,bz,
    rr_probe_onto w rs ns am_unit,rr_probe_onto w pair.1 nt am_unit,
    fun shared => ne ((rr_probe_unit w rs st).mp shared)⟩

/-- The other value of the multiplier above the cube 1. -/
theorem rr_probe_half (w : rw_marked Q e o f M D P) :
    ∃ m, Aligned Q e m ∧ IntrinsicSum Q m m e ∧ ¬ SameRow Q m o ∧
      am_mul Q e o e m m ∧ hs_cube Q e o e e ∧ Critical Q e o m ∧
      RRShared Q e o m m e e := by
  obtain ⟨a,ee⟩ := (an_group w).reversible.toProbeSum.total e e
  have ra := an_sum_axis w am_unit am_unit ee
  obtain ⟨m,ma⟩ := ap_divide w ra am_unit (ri_two_live w ee)
  have mm := (ri_double w ee).mp (aq_comm w ma ra)
  have rm := ad_axis w ma
  have nm : ¬ SameRow Q m o := fun h => am_one_live w ((am_zero w ma).mpr (.inl h))
  exact ⟨m,rm,mm,nm,am_one_left,⟨e,am_one_left,am_one_left⟩,
    (rr_probe_critical w rm mm nm am_one_left).mp ⟨e,am_star_one,am_one_left⟩,
    (rr_probe_unit w rm mm).mpr am_refl⟩

#print axioms rr_probe_equal_cubes
#print axioms rr_probe_shift
#print axioms rr_probe_cube
#print axioms RRProbeCollision
#print axioms rr_probe_six
#print axioms rr_probe_half
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

