import RHGaugeHamiltonSplit

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

variable {sign : Bool}
variable {U V W Z : X × X}
variable {A : (X × X) → (X × X) → Prop}

/-- Skewness of A descends to its diagonal quotient r. -/
theorem gauge_hamilton_skew (w : rw_marked Q e o f M D P)
    (sk : GaugeSkew Q e o sign A) (av : A (e,x) V)
    (base : hs_pair Q e o sign e x e x d) (pd : ro_positive Q e o d)
    (vs : hs_form Q e o sign V (e,x) a) (rd' : am_mul Q e o r d a)
    (rs : am_star Q e o r s) : IntrinsicSum Q r s o := by
  have rd := hs_axis w base
  obtain ⟨_,sd,_⟩ := am_total w (am_star_axis w (am_star_rev w rs)) d
  have sv := hs_swap w vs (ac_star_product w rs (hs_adjoint w base base) rd' sd)
  have z := sk _ _ _ _ _ _ av av vs sv
  obtain ⟨l,sum⟩ := (an_group w).reversible.toProbeSum.total r s
  obtain ⟨_,dl,_⟩ := am_total w rd l
  have eq := (an_group w).single (ag_distrib w sum (aq_comm w rd' rd) (aq_comm w sd rd) dl) z
  have lo := (am_cancel w pd.2 dl (am_zero_right w rd)).mpr eq
  exact (ag_rows w am_refl am_refl lo).mp sum

/-- Conjugate the horizontal splitting and move the infinitesimal
    generator from the second slot to the first. This accounts for the
    change of the numerator's first slot. -/
theorem gauge_hamilton_reverse (w : rw_marked Q e o f M D P)
    (sk : GaugeSkew Q e o sign A) (av : A (e,x) V) (aw : A (o,j) W)
    (base : hs_pair Q e o sign e x e x d) (pd : ro_positive Q e o d)
    (vs : hs_form Q e o sign V (e,x) a) (rd' : am_mul Q e o r d a)
    (ws : hs_form Q e o sign W (e,x) b) (vj : hs_form Q e o sign V (o,j) c)
    (hk : am_star Q e o h k) (yz : am_star Q e o y z)
    (rh : am_mul Q e o r h p) (rk : am_mul Q e o r k q)
    (yp : IntrinsicSum Q y p c) : IntrinsicSum Q b z q := by
  obtain ⟨s,rs,star,_⟩ := am_star_total w (ad_axis w rd')
  have inv := gauge_hamilton_skew w sk av base pd vs rd' star
  obtain ⟨l,sl,_⟩ := am_total w rs k
  have ql := ad_right w (an_group w) inv rk sl am_zero_left
  have pl := ac_star_product w star hk rh sl
  obtain ⟨_,zl⟩ := (an_group w).reversible.toProbeSum.total z l
  have jv := hs_swap w vj (ap_star_add w yz pl yp zl)
  have sum := sk _ _ _ _ _ _ aw av ws jv
  obtain ⟨_,bz⟩ := (an_group w).reversible.toProbeSum.total b z
  have eq := (an_group w).cancel (an_swap w (defect_assoc w bz zl sum)) (an_swap w ql) am_refl
  exact (ag_rows w am_refl am_refl eq).mp bz

/-- Combine the two numerator coefficients. Their vertical terms are
    exactly the product r dB already present in the quotient rule. -/
theorem gauge_hamilton_cancel (w : rw_marked Q e o f M D P)
    (yp : IntrinsicSum Q y p c) (bz : IntrinsicSum Q b z q)
    (bc : IntrinsicSum Q b c g) (pq : IntrinsicSum Q p q n)
    (tn : IntrinsicSum Q t n g) : IntrinsicSum Q t z y := by
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨_,yn⟩ := add y n
  have cq := defect_assoc w yp pq yn
  have gz := defect_assoc w (an_swap w bc) bz cq
  obtain ⟨_,tz⟩ := add t z
  have eq := (an_group w).cancel (az_rotate w (an_swap w tn) tz gz) (an_swap w yn) am_refl
  exact (ag_rows w am_refl am_refl eq).mp tz

#print axioms gauge_hamilton_skew
#print axioms gauge_hamilton_reverse
#print axioms gauge_hamilton_cancel
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
