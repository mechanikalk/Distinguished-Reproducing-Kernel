import RHShellRadius

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f x y q t : X}

/-- On the compact chart both parts of the unit are squares.
    Multiplication by the live diagonal product identifies the quadrance
    with the Gram determinant divided by that product. -/
theorem probe_metric_compact (w : rw_marked Q e o f M D P)
    (h : hs_read Q e o true e x e y q t) :
    IntrinsicSum Q q t e ∧ ro_real_square Q e o t ∧ ro_real_square Q e o q ∧
      (SameRow Q q o ↔ SameRow Q x y) := by
  have rq := am_star_axis w (hs_laws w h).2.1
  obtain ⟨i,j,c,d,r,s,xx,yy,xy,yx,ij,cd,nr,div,qt⟩ := h
  have pj := compact_positive w yy
  have pr := ro_times w (compact_positive w xx) pj ij
  obtain ⟨g,sg,ng,zero⟩ := form_cauchy w xx yy pj.2 xy yx ij cd
  have tr := (hs_div_exact w (am_closed w ij (hs_axis w yy)) nr).mp div
  obtain ⟨u,qu,_⟩ := am_total w rq r
  have su := ad_right w (an_group w) (an_swap w qt) tr qu am_one_left
  have qg := am_move w qu am_refl am_refl ((an_group w).cancel su sg am_refl)
  have eq := zero.trans (affine_multiple w)
  exact ⟨qt,ro_quot w pr.1 (rr_norm w (hs_adjoint w xy yx) cd) nr tr,
    ro_quot w pr.1 ng nr qg,
    fun z => eq.mp ((am_zero w qg).mpr (.inl z)),
    fun z => ((am_zero w qg).mp (eq.mpr z)).resolve_right nr⟩

/-- On the open ball the excess of the reading over one is the negative
    of the quadrance. The same row test detects its zero. -/
theorem probe_metric_ball (w : rw_marked Q e o f M D P)
    (bx : rball Q e o x) (by' : rball Q e o y)
    (h : hs_read Q e o false e x e y q t) :
    IntrinsicSum Q q t e ∧ ro_positive Q e o t ∧
      ∃ g, IntrinsicSum Q e g t ∧ IntrinsicSum Q q g o ∧
        ro_real_square Q e o g ∧ (SameRow Q g o ↔ SameRow Q x y) := by
  obtain ⟨g,eg,ng,zero⟩ := ball_minimum w bx by' h
  have qt := (hs_laws w h).1
  obtain ⟨p,qp⟩ := (an_group w).reversible.onto q o
  have pg := (an_group w).cancel (ro_back w (an_swap w qt) qp) eg am_refl
  exact ⟨qt,ro_rise w ng (ro_unit w) (an_swap w eg),g,eg,
    (ag_rows w am_refl pg am_refl).mp qp,ng,zero⟩

/-- Both signs use the same normalized reading t. Its signed complement
    g is a square on the corresponding domain. -/
theorem probe_metric_bounds (w : rw_marked Q e o f M D P) (sign : Bool) (x y : X)
    (valid : sign = false → rball Q e o x ∧ rball Q e o y) :
    ∃ q t g, hs_read Q e o sign e x e y q t ∧ hs_sign Q o sign q g ∧
      ro_real_square Q e o t ∧ ro_real_square Q e o g ∧
      (SameRow Q g o ↔ SameRow Q x y) := by
  cases sign with
  | true =>
    obtain ⟨q,t,h⟩ := hs_affine_compact w x y
    obtain ⟨_,nt,nq,zero⟩ := probe_metric_compact w h
    exact ⟨q,t,q,h,am_refl,nt,nq,zero⟩
  | false =>
    obtain ⟨bx,by'⟩ := valid rfl
    obtain ⟨q,t,h,_⟩ := hs_affine_ball w bx by'
    obtain ⟨_,pt,g,_,qg,ng,zero⟩ := probe_metric_ball w bx by' h
    exact ⟨q,t,g,h,qg,pt.1,ng,zero⟩

#print axioms probe_metric_compact
#print axioms probe_metric_ball
#print axioms probe_metric_bounds
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
