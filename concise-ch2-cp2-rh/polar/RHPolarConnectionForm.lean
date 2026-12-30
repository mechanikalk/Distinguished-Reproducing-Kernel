import RHPolarConnectionJet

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

/-- In the two signed charts, with B = d, a = ε〈u,x〉 and b = ε〈x,u〉,
    the equation is b + 2 B α(u) = a. -/
theorem polar_connection_formula (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e x d) (h : PolarConnection Q e o sign x u p)
    (ua : SignedProbe Q e o sign x u a) (ub : SignedProbe Q e o sign u x b)
    (dp : am_mul Q e o d p n) (nn : IntrinsicSum Q n n c) : IntrinsicSum Q b c a := by
  obtain ⟨_,mn,bn⟩ := polar_connection_midpoint w base h ua ub dp
  exact az_rotate w bn nn mn

theorem polar_connection_unique (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (h : PolarConnection Q e o sign x u p) (g : PolarConnection Q e o sign x u q) :
    p = q := by
  obtain ⟨d,base⟩ := hs_total w sign am_unit am_unit x x
  obtain ⟨pd,rq⟩ := polar_connection_domain w base g
  obtain ⟨_,ua⟩ := signed_total w sign x u
  obtain ⟨_,ub⟩ := signed_total w sign u x
  obtain ⟨n,dp,_⟩ := am_total w (hs_axis w base) p
  obtain ⟨m,dq,_⟩ := am_total w (hs_axis w base) q
  obtain ⟨_,nn⟩ := (an_group w).reversible.toProbeSum.total n n
  obtain ⟨_,mm⟩ := (an_group w).reversible.toProbeSum.total m m
  have eq := (an_group w).cancel (polar_connection_formula w base h ua ub dp nn)
    (polar_connection_formula w base g ua ub dq mm) am_refl
  exact pin (rw_exact pin rq) ((am_cancel w pd.2 dp dq).mpr (ri_half_unique w nn mm eq))

/-- The skew-adjoint part of a scalar, with the factor two cleared. -/
def PolarConnectionPart (Q : X → X → Prop) (e o a p : X) :=
  ∃ b c, am_star Q e o a b ∧ IntrinsicSum Q p p c ∧ IntrinsicSum Q b c a

theorem polar_connection_part_unique (w : rw_marked Q e o f M D P)
    (h : PolarConnectionPart Q e o a p) (g : PolarConnectionPart Q e o a q) :
    SameRow Q p q := by
  obtain ⟨_,_,ab,pp,bc⟩ := h
  obtain ⟨_,_,ab',qq,bc'⟩ := g
  have eq := am_star_congr w ab ab' am_refl
  exact ri_half_unique w pp qq
    ((an_group w).cancel ((ag_rows w eq am_refl am_refl).mp bc) bc' am_refl)

theorem polar_connection_part_skew (w : rw_marked Q e o f M D P)
    (h : PolarConnectionPart Q e o a p) (pq : am_star Q e o p q) : IntrinsicSum Q p q o := by
  have group := an_group w
  have add := group.reversible.toProbeSum.total
  have zero := group.reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨b,c,ab,pp,bc⟩ := h
  obtain ⟨d,qq⟩ := add q q
  obtain ⟨_,ad⟩ := add a d
  have eb := am_star_congr w (ap_star_add w (am_star_rev w ab)
    (ap_star_add w pq pq pp qq) bc ad) ab am_refl
  obtain ⟨_,cd⟩ := add c d
  have eq := group.cancel (az_rotate w bc cd ad) (zero b).2 eb
  obtain ⟨_,sum⟩ := add p q
  have eo := ri_half_unique w (raq_medial w pp qq sum sum cd) (zero o).1 eq
  exact (ag_rows w am_refl am_refl eo).mp sum

theorem polar_connection_skew (w : rw_marked Q e o f M D P)
    (h : PolarConnection Q e o sign x u p) (pq : am_star Q e o p q) :
    IntrinsicSum Q p q o := by
  obtain ⟨d,base⟩ := hs_total w sign am_unit am_unit x x
  have rd := hs_axis w base
  obtain ⟨a,ua⟩ := signed_total w sign x u
  obtain ⟨b,ub⟩ := signed_total w sign u x
  obtain ⟨n,dp,_⟩ := am_total w rd p
  obtain ⟨_,dq,_⟩ := am_total w rd q
  obtain ⟨c,nn⟩ := (an_group w).reversible.toProbeSum.total n n
  have part : PolarConnectionPart Q e o a n :=
    ⟨b,c,polar_connection_adjoint w ua ub,nn,polar_connection_formula w base h ua ub dp nn⟩
  have star := ac_star_product w (hs_adjoint w base base) pq dp dq
  obtain ⟨s,sum⟩ := (an_group w).reversible.toProbeSum.total p q
  obtain ⟨_,ds,_⟩ := am_total w rd s
  have eq := (an_group w).single (ag_distrib w sum dp dq ds) (polar_connection_part_skew w part star)
  have so := (am_cancel w (polar_connection_domain w base h).1.2 ds (am_zero_right w rd)).mpr eq
  exact (ag_rows w am_refl am_refl so).mp sum

#print axioms polar_connection_formula
#print axioms polar_connection_unique
#print axioms PolarConnectionPart
#print axioms polar_connection_part_unique
#print axioms polar_connection_part_skew
#print axioms polar_connection_skew
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
