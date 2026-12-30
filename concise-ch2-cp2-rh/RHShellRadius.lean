import RHBoundLaws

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
variable {sign : Bool}
variable {A B C E F G H I J N R S T U V W Y Z : X}

/-- The same recovered squared radius gives both signed form diagonals. -/
theorem shell_equations (w : rw_marked Q e o f M D P)
    (xx : ap_value Q e o x x r) :
    (hs_pair Q e o true e x e x p ↔ IntrinsicSum Q e r p) ∧
    (hs_pair Q e o false e x e x m ↔ IntrinsicSum Q m r e) := by
  constructor
  · refine ⟨fun h => ?_,fun h => (hs_affine w).mpr ⟨r,r,xx,am_refl,h⟩⟩
    obtain ⟨a,b,xa,ab,eb⟩ := (hs_affine w).mp h
    exact (ag_rows w am_refl (am_trans (am_rev ab) (ap_unique w xa xx)) am_refl).mp eb
  constructor
  · intro h
    obtain ⟨a,b,xa,ab,eb⟩ := (hs_affine w).mp h
    exact (ag_rows w am_refl (ap_unique w xa xx) am_refl).mp (ro_back w eb (an_swap w ab))
  intro mr
  obtain ⟨v,rv⟩ := (an_group w).reversible.onto r o
  exact (hs_affine w).mpr ⟨r,v,xx,rv,ro_back w mr rv⟩

/-- Every value at least one is attained already on the scalar axis. -/
theorem shell_compact_range (w : rw_marked Q e o f M D P) :
    (∃ x, hs_pair Q e o true e x e x p) ↔
      ∃ r, IntrinsicSum Q e r p ∧ ro_real_square Q e o r := by
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨r,xx,_⟩ := ap_total w x x
    exact ⟨r,(shell_equations (m:=o) w xx).1.mp h,ro_diag w xx⟩
  rintro ⟨r,er,x,fixed,sq⟩
  exact ⟨x,(hs_affine w).mpr ⟨r,r,norm_pair_axis w ⟨x,fixed,sq⟩,am_refl,er⟩⟩

/-- On the open ball the other diagonal fills the interval (0,1]. -/
theorem shell_ball_range (w : rw_marked Q e o f M D P) :
    (∃ x, rball Q e o x ∧ hs_pair Q e o false e x e x m) ↔
      ro_positive Q e o m ∧ ∃ r, IntrinsicSum Q m r e ∧ ro_real_square Q e o r := by
  constructor
  · rintro ⟨x,bx,h⟩
    obtain ⟨r,xx,_⟩ := ap_total w x x
    exact ⟨(hs_ball w h).mp bx,r,(shell_equations (p:=e) w xx).2.mp h,ro_diag w xx⟩
  rintro ⟨pos,r,mr,x,fixed,sq⟩
  have xx := norm_pair_axis w (p:=x) (n:=r) ⟨x,fixed,sq⟩
  have h := (shell_equations (p:=e) w xx).2.mpr mr
  exact ⟨x,(hs_ball w h).mpr pos,h⟩

/-- The zero of the signed denominator is exactly the unit sphere. -/
theorem shell_boundary (w : rw_marked Q e o f M D P)
    (xx : ap_value Q e o x x r) (minus : hs_pair Q e o false e x e x m) :
    SameRow Q m o ↔ SameRow Q r e := by
  have rm := an_swap w ((shell_equations (p:=e) w xx).2.mp minus)
  exact ⟨fun z => (rc_add_zero w z).mp rm,fun re =>
    (an_group w).cancel rm ((an_group w).reversible.toProbeSum.zero (ra_origin w) r).2 (am_rev re)⟩

/-- The radius itself is the unique nonnegative square root, including
    the zero row. The signed diagonal is not needed to choose a root. -/
theorem shell_radius (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (xx : ap_value Q e o x x r) :
    ∃ a, ro_real_square Q e o a ∧ am_mul Q e o a a r ∧
      ∀ b, ro_real_square Q e o b → am_mul Q e o b b r → b = a := by
  have get : ∃ a, ro_real_square Q e o a ∧ am_mul Q e o a a r := by
    rcases ro_cases w r with z|live
    · exact ⟨o,ro_zero,am_move w am_zero_left am_refl am_refl (am_rev z)⟩
    obtain ⟨u,st,sq⟩ := ro_diag w xx
    have nu := fun h => live ((am_zero w sq).mpr (.inl h))
    obtain ⟨a,_,pos,prod,_⟩ := normalize w pin (ad_axis w sq) nu ⟨u,st,sq⟩
    exact ⟨a,pos.1,prod⟩
  obtain ⟨a,na,aa⟩ := get
  refine ⟨a,na,aa,?_⟩
  intro b nb bb
  apply pin (rw_exact pin (ad_axis w aa))
  rcases rr_square_split w bb aa with eq|neg
  · exact eq
  have z := ro_proper w nb na neg
  exact am_trans z.1 (am_rev z.2)

/-- If a is the radius and d = 1 − a, the ball denominator m lies
    between d and 2d. The two gaps are a·d and d² respectively. -/
theorem shell_squeeze (w : rw_marked Q e o f M D P)
    (xx : ap_value Q e o x x r) (minus : hs_pair Q e o false e x e x m)
    (bx : rball Q e o x) (na : ro_real_square Q e o a) (aa : am_mul Q e o a a r) :
    ∃ d l j t, IntrinsicSum Q a d e ∧ ro_positive Q e o d ∧
      am_mul Q e o a d l ∧ ro_real_square Q e o l ∧ IntrinsicSum Q d l m ∧
      am_mul Q e o d d j ∧ ro_real_square Q e o j ∧
      IntrinsicSum Q d d t ∧ IntrinsicSum Q m j t := by
  have g := an_group w
  have mr := (shell_equations (p:=e) w xx).2.mp minus
  have pm := (hs_ball w minus).mp bx
  have ra := ad_axis w aa
  obtain ⟨d,ad⟩ := g.reversible.onto a e
  have rd := az_diff_axis w ra am_unit ad
  obtain ⟨l,al,_⟩ := am_total w ra d
  have dl := az_difference w ad (an_swap w mr) (ag_distrib w ad aa al (am_one_right w ra))
  obtain ⟨s,ea⟩ := g.reversible.toProbeSum.total e a
  have ps := ro_rise w na (ro_unit w) (an_swap w ea)
  obtain ⟨u,sd,_⟩ := am_total w (an_sum_axis w am_unit ra ea) d
  have sm := am_move w sd am_refl am_refl (g.single (ad_right w g ea am_one_left al sd) dl)
  have pd : ro_positive Q e o d :=
    ⟨ro_quot w ps.1 pm.1 ps.2 (aq_comm w sm rd),fun z => pm.2 ((am_zero w sm).mpr (.inr z))⟩
  obtain ⟨j,dj,_⟩ := am_total w rd d
  have lj := ad_right w g ad al dj am_one_left
  obtain ⟨t,dd⟩ := g.reversible.toProbeSum.total d d
  exact ⟨d,l,j,t,ad,pd,al,ro_product w na pd.1 al,dl,dj,ro_product w pd.1 pd.1 dj,dd,
    an_swap w (az_rotate w (an_swap w lj) (an_swap w dl) dd)⟩

#print axioms shell_equations
#print axioms shell_compact_range
#print axioms shell_ball_range
#print axioms shell_boundary
#print axioms shell_radius
#print axioms shell_squeeze
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
