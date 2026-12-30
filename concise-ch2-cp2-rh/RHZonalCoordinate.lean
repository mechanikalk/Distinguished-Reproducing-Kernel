import RHBandReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a d q s t u x y : X} {sign : Bool}
variable {R : (X × X) → (X × X) → Prop}

/-- At the origin the numerator is one. Here s is the squared length,
    a is εs, d is 1+εs and t is η. Retain the non-null domain of the
    actual reading, including on the negative face outside the ball. -/
theorem zonal_coordinate (w : rw_marked Q e o f M D P)
    (xx : ap_value Q e o x x s) (sgn : hs_sign Q o sign s a) (base : IntrinsicSum Q e a d) :
    hs_read Q e o sign e x e o q t ↔
      ¬ SameRow Q d o ∧ IntrinsicSum Q q t e ∧ am_mul Q e o d t e ∧ am_mul Q e o d q a := by
  have diag : hs_pair Q e o sign e x e x d := (hs_affine w).mpr ⟨s,a,xx,sgn,base⟩
  have rd := hs_axis w diag
  have oo := (radial_origin w sign o).1
  obtain ⟨xo,ox⟩ := radial_origin w sign x
  constructor
  · intro read
    obtain ⟨nd,td,qt⟩ := read_products w diag oo xo ox (am_one_right w rd) am_one_left read
    have dt := am_reverse w td
    obtain ⟨b,dq,_⟩ := am_total w rd q
    have eb := ag_distrib w (an_swap w qt) dt dq (am_one_right w rd)
    exact ⟨nd,qt,dt,am_move w dq am_refl am_refl ((an_group w).cancel eb base am_refl)⟩
  rintro ⟨nd,qt,dt,_⟩
  exact ⟨d,e,e,e,d,e,diag,oo,xo,ox,am_one_right w rd,am_one_left,nd,
    (hs_div_exact w rd nd).mpr (am_reverse w dt),qt⟩

/-- Recover all radial inputs from the point and the signed reading. -/
theorem zonal_origin (w : rw_marked Q e o f M D P)
    (read : hs_read Q e o sign e x e o q t) :
    ∃ s a d, ap_value Q e o x x s ∧ hs_sign Q o sign s a ∧ IntrinsicSum Q e a d ∧
      ¬ SameRow Q d o ∧ IntrinsicSum Q q t e ∧ am_mul Q e o d t e ∧ am_mul Q e o d q a := by
  obtain ⟨d,diag⟩ := hs_total w sign am_unit am_unit x x
  obtain ⟨s,a,xx,sgn,base⟩ := (hs_affine w).mp diag
  exact ⟨s,a,d,xx,sgn,base,(zonal_coordinate w xx sgn base).mp read⟩

/-- Carrying the second point to the origin preserves both measured values. -/
theorem zonal_chart_read (w : rw_marked Q e o f M D P)
    (law : hs_preserves Q e o sign R) (xu : ChartPart Q e o R x u) (yo : ChartPart Q e o R y o) :
    hs_read Q e o sign e x e y q t ↔ hs_read Q e o sign e u e o q t := by
  obtain ⟨_,ni,_,h,b⟩ := xu
  obtain ⟨_,nj,_,g,c⟩ := yo
  exact automorphy_read w law h g ni nj b c

/-- For the whole chart at once, the excluded inputs are precisely
    those orthogonal to the chosen center. -/
theorem zonal_chart_domain (w : rw_marked Q e o f M D P)
    (law : hs_preserves Q e o sign R) (all : hs_defined Q e R) (yo : ChartPart Q e o R y o) :
    (∃ u, ChartPart Q e o R x u) ↔ ¬ hs_pair Q e o sign e x e y o := by
  obtain ⟨U,h⟩ := all (e,x) am_unit
  obtain ⟨i,ni,V,g,b⟩ := yo
  obtain ⟨j,rj,ij,_⟩ := am_star_total w (ad_axis w b.1)
  have nj : ¬ SameRow Q j o := fun z => ni ((aq_star_zero w ij).mp z)
  obtain ⟨m,ju,_⟩ := am_total w rj U.1
  have ru := lift_image_axis w law am_unit h
  have pair := hs_second w (carrier_read w sign ru U.2) ij b.1 b.2 ju
  refine (lift_iff w law all h).trans ⟨?_,?_⟩
  · intro nu zero
    have z := (hs_zero w pair).mpr ((law h g o).mp zero)
    exact nu (((am_zero w ju).mp z).resolve_left nj)
  intro live uz
  exact live ((law h g o).mpr ((hs_zero w pair).mp ((am_zero w ju).mpr (.inr uz))))

theorem zonal_compact_center (w : rw_marked Q e o f M D P) (y : X) :
    ∃ R, hs_defined Q e R ∧ hs_preserves Q e o true R ∧ ChartPart Q e o R y o ∧
      ∀ x, ((∃ u, ChartPart Q e o R x u) ↔ ¬ hs_pair Q e o true e x e y o) ∧
        ∀ u, ChartPart Q e o R x u → ∀ q t,
          hs_read Q e o true e x e y q t ↔ hs_read Q e o true e u e o q t := by
  obtain ⟨R,all,law,yo⟩ := (signed_orbit w y o).1
  exact ⟨R,all,law,yo,fun _ => ⟨zonal_chart_domain w law all yo,
    fun _ xu _ _ => zonal_chart_read w law xu yo⟩⟩

theorem zonal_ball_center (w : rw_marked Q e o f M D P) (by' : rball Q e o y) :
    ∃ R, hs_defined Q e R ∧ hs_preserves Q e o false R ∧ ChartPart Q e o R y o ∧
      ∀ x, rball Q e o x → ∃ u, ChartPart Q e o R x u ∧ rball Q e o u ∧
        ∀ q t, hs_read Q e o false e x e y q t ↔ hs_read Q e o false e u e o q t := by
  obtain ⟨R,all,law,yo⟩ := ((signed_orbit w y o).2 by').mp (rball_origin w)
  refine ⟨R,all,law,yo,?_⟩
  intro x bx
  obtain ⟨u,i,xu⟩ := ball_lift_total w law all bx
  exact ⟨u,⟨i,xu⟩,(ball_lift_iff w law xu).mp bx,
    fun _ _ => zonal_chart_read w law ⟨i,xu⟩ yo⟩

#print axioms zonal_coordinate
#print axioms zonal_origin
#print axioms zonal_chart_read
#print axioms zonal_chart_domain
#print axioms zonal_compact_center
#print axioms zonal_ball_center
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
