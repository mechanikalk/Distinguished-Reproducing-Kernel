import RHGaugeHamiltonJet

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

/-- Probe the inverse response against a second direction. The mixed
    term has the normalized logarithmic derivative as coefficient. -/
theorem gauge_hamilton_probe (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e x d) (lq : PolarConnectionLog Q e o sign x u q)
    (gu : TangentPair Q e o sign x x u j a) (sg : hs_sign Q o sign a b)
    (sj : hs_form Q e o sign (e,x) (o,j) h) (uj : hs_form Q e o sign (o,u) (o,j) c)
    (db : am_mul Q e o d b y) (qh : am_mul Q e o q h z) : IntrinsicSum Q y z c := by
  obtain ⟨v,uv,vj⟩ := gu
  have nd : ¬ SameRow Q d o := fun eq => ((response_iff w).mp uv).1 ((hs_zero w base).mp eq)
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨_,ua⟩ := signed_total w sign x u
  have qd := polar_connection_log_read w base lq ua
  obtain ⟨l,jx⟩ := signed_total w sign j x
  have sx : hs_pair Q e o sign e x o j l := by
    obtain ⟨k,xx,sg'⟩ := jx
    exact ⟨o,o,k,l,am_star_zero,am_zero_right w am_unit,xx,sg',(zero l).1⟩
  obtain ⟨t,ju⟩ := signed_total w sign j u
  have ux : hs_pair Q e o sign o u o j t := by
    obtain ⟨k,xx,sg'⟩ := ju
    exact ⟨o,o,k,t,am_star_zero,am_zero_left,xx,sg',(zero t).1⟩
  have ql := am_move w qh am_refl (hs_unique w sj sx) am_refl
  have sum := response_probed w base nd uv ua qd ⟨a,vj,sg⟩ jx ju db
    (aq_comm w ql (hs_axis w sx))
  exact (ag_rows w am_refl am_refl (hs_unique w ux uj)).mp sum

/-- The quotient H(V,S)/B splits into the leading component of V
    plus the logarithmic derivative on the affine fundamental vector. -/
theorem gauge_hamilton_leading (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e x d) (pd : ro_positive Q e o d)
    (field : GaugeHamiltonField Q e o x V u)
    (vs : hs_form Q e o sign V (e,x) a) (rd' : am_mul Q e o r d a)
    (lq : PolarConnectionLog Q e o sign x u q) :
    IntrinsicSum Q V.1 q r := by
  obtain ⟨_,vx,yu⟩ := field
  have rv := ad_axis w vx
  obtain ⟨l,ua⟩ := signed_total w sign x u
  have qd := polar_connection_log_read w base lq ua
  obtain ⟨n,vd,_⟩ := am_total w rv d
  obtain ⟨_,nl⟩ := (an_group w).reversible.toProbeSum.total n l
  have part := hs_first w base (am_one_right w rv) vx vd
  have hit := hs_add w part (polar_connection_probe w ua)
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) V.1).2 yu nl
  obtain ⟨s,vq⟩ := (an_group w).reversible.toProbeSum.total V.1 q
  obtain ⟨_,sd,_⟩ := am_total w (an_sum_axis w rv (ad_axis w qd) vq) d
  have eq := am_trans ((an_group w).single (ad_right w (an_group w) vq vd qd sd) nl)
    (hs_unique w hit vs)
  have rd := hs_axis w base
  have same := (am_cancel w pd.2 (aq_comm w sd rd) (aq_comm w rd' rd)).mpr eq
  exact (ag_rows w am_refl am_refl same).mp vq

/-- The vertical contribution has coefficient r. The horizontal
    contribution is the signed tangent pairing times the diagonal. -/
theorem gauge_hamilton_split (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e x d) (pd : ro_positive Q e o d)
    (field : GaugeHamiltonField Q e o x V u)
    (vs : hs_form Q e o sign V (e,x) a) (rd' : am_mul Q e o r d a)
    (sj : hs_form Q e o sign (e,x) (o,j) h) (vj : hs_form Q e o sign V (o,j) c)
    (gu : TangentPair Q e o sign x x u j g) (sg : hs_sign Q o sign g b)
    (db : am_mul Q e o d b y) (rh : am_mul Q e o r h z) : IntrinsicSum Q y z c := by
  obtain ⟨q,lq⟩ := polar_connection_log_total w base pd u
  have vq := gauge_hamilton_leading w base pd field vs rd' lq
  obtain ⟨_,vx,xu⟩ := field
  have rv := ad_axis w vx
  obtain ⟨k,vh,_⟩ := am_total w rv h
  obtain ⟨l,qh,_⟩ := am_total w (polar_connection_log_axis w lq) h
  have lk := an_swap w (ad_right w (an_group w) vq vh qh rh)
  obtain ⟨t,uj⟩ := hs_total w sign (am_null w) (am_null w) u j
  have yl := gauge_hamilton_probe w base lq gu sg sj uj db qh
  obtain ⟨_,kt⟩ := (an_group w).reversible.toProbeSum.total k t
  have hit := hs_add w (hs_first w sj (am_one_right w rv) vx vh) uj
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) V.1).2 xu kt
  exact az_rotate w yl lk (an_swap w ((ag_rows w am_refl am_refl (hs_unique w hit vj)).mp kt))

#print axioms gauge_hamilton_probe
#print axioms gauge_hamilton_leading
#print axioms gauge_hamilton_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
