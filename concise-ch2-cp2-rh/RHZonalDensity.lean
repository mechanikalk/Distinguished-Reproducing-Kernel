import RHZonalCoordinate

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

variable {sign : Bool} {h : X}

/-- Cubing the reciprocal t of D gives the reciprocal of D³. -/
theorem zonal_cube_inverse (w : rw_marked Q e o f M D P)
    (dt : am_mul Q e o d t e) (dc : hs_cube Q e o d c) (tm : hs_cube Q e o t m) :
    am_mul Q e o c m e := by
  obtain ⟨r,cm,_⟩ := am_total w (cube_input w dc).2 m
  have er := hs_cube_product w dc tm dt cm
  exact am_move w cm am_refl am_refl (cube_same w er ⟨e,am_one_left,am_one_left⟩)

/-- On either radial face, the determinant of the actual metric is t³.
    A signed reading has already excluded the singular denominator. -/
theorem zonal_metric_iff (w : rw_marked Q e o f M D P)
    (read : hs_read Q e o sign e x e o q t) :
    PlaneDet Q e o f (ChartMetric Q e o sign x x) m ↔ hs_cube Q e o t m := by
  obtain ⟨d,base⟩ := hs_total w sign am_unit am_unit x x
  have td := radial_inverse w base read
  have dt := am_reverse w td
  obtain ⟨c,dc,_⟩ := denominator_cube w (ad_axis w dt)
  refine (metric_det w base dc).trans ⟨?_,zonal_cube_inverse w dt dc⟩
  intro cm
  obtain ⟨u,tu,_⟩ := denominator_cube w (ad_axis w td)
  have cu := zonal_cube_inverse w dt dc tu
  have nc := fun z => am_one_live w ((am_zero w cm).mpr (.inl z))
  obtain ⟨b,tt,tb⟩ := tu
  exact ⟨b,tt,am_move w tb am_refl am_refl ((am_cancel w nc cu cm).mpr am_refl)⟩

theorem zonal_response_iff (w : rw_marked Q e o f M D P)
    (read : hs_read Q e o sign e x e o q t) :
    PlaneDet Q e o f (FirstResponse Q e o sign x x) m ↔ hs_cube Q e o t m :=
  (response_det w).trans (zonal_metric_iff w read)

/-- The signed chart factor h = ε t² solves D h = ε t. The right
    side is ε(1-q), the first coefficient after varying s in D q = εs. -/
theorem zonal_jacobian (w : rw_marked Q e o f M D P)
    (dt : am_mul Q e o d t e) (tt : am_mul Q e o t t b) (bh : hs_sign Q o sign b h) :
    ∃ r, am_mul Q e o d h r ∧ hs_sign Q o sign t r := by
  obtain ⟨u,du,_⟩ := am_total w (ad_axis w dt) b
  have db := am_move w du am_refl am_refl (am_rev (am_assoc w dt tt am_one_left du))
  obtain ⟨r,dh,_⟩ := am_total w (ad_axis w dt) h
  exact ⟨r,dh,hs_sign_scale w bh db dh⟩

/-- Multiplying the metric determinant by s and removing the signed
    chart factor leaves exactly q. The identity is valid at s = 0. -/
theorem zonal_weight (w : rw_marked Q e o f M D P)
    (rs : Aligned Q e s) (sa : hs_sign Q o sign s a)
    (dt : am_mul Q e o d t e) (dq : am_mul Q e o d q a)
    (tt : am_mul Q e o t t b) (bh : hs_sign Q o sign b h) (tb : am_mul Q e o t b m) :
    ∃ v z, am_mul Q e o q b v ∧ hs_sign Q o sign v z ∧
      am_mul Q e o s m z ∧ am_mul Q e o q h z := by
  have rt := ad_axis w tt
  have rb := am_closed w tt rt
  obtain ⟨u,tu,_⟩ := am_total w rt a
  have ta := am_move w tu am_refl am_refl (am_rev (am_assoc w (am_reverse w dt) dq am_one_left tu))
  obtain ⟨p,ts,_⟩ := am_total w rt s
  have pq := hs_sign_scale w sa ts ta
  have rp := am_closed w ts rs
  obtain ⟨v,bq,_⟩ := am_total w rb q
  obtain ⟨z,bp,_⟩ := am_total w rb p
  have ms := am_compose w (aq_comm w tb rb) ts bp
  have qb := aq_comm w bq (hs_sign_axis w rp pq)
  exact ⟨v,z,qb,hs_sign_scale w (hs_reverse_sign w pq) bq bp,aq_comm w ms rs,
    signed_product_cancel w rp rb (aq_comm w bp rp) pq bh⟩

/-- Recover the radial density from the signed origin reading alone.
    The same m is measured by both the chart metric and its response.
    Here D = 1+εs, t = 1/D, b = t², h = εb, m = t³ and s m = q h. -/
theorem zonal_density (w : rw_marked Q e o f M D P)
    (read : hs_read Q e o sign e x e o q t) :
    ∃ s a d b h m v z, ap_value Q e o x x s ∧ hs_sign Q o sign s a ∧
      IntrinsicSum Q e a d ∧ ¬ SameRow Q d o ∧ IntrinsicSum Q q t e ∧
      am_mul Q e o d t e ∧ am_mul Q e o d q a ∧
      am_mul Q e o t t b ∧ hs_sign Q o sign b h ∧ ¬ SameRow Q h o ∧
      (∃ r, am_mul Q e o d h r ∧ hs_sign Q o sign t r) ∧
      hs_cube Q e o t m ∧ PlaneDet Q e o f (ChartMetric Q e o sign x x) m ∧
      PlaneDet Q e o f (FirstResponse Q e o sign x x) m ∧
      am_mul Q e o q b v ∧ hs_sign Q o sign v z ∧ am_mul Q e o s m z ∧ am_mul Q e o q h z := by
  obtain ⟨s,a,d,xx,sa,base,nd,qt,dt,dq⟩ := zonal_origin w read
  have rt := ad_axis w (am_reverse w dt)
  have nt := fun o' => am_one_live w ((am_zero w dt).mpr (.inr o'))
  obtain ⟨b,tt,_⟩ := am_total w rt t
  obtain ⟨h,bh⟩ := hs_sign_total w sign b
  obtain ⟨m,tb,_⟩ := am_total w rt b
  have tm : hs_cube Q e o t m := ⟨b,tt,tb⟩
  have nh := fun z => aq_live w tt nt nt ((hs_sign_zero w bh).mp z)
  obtain ⟨v,z,weight⟩ := zonal_weight w (am_star_axis w (ro_self w (ro_diag w xx))) sa dt dq tt bh tb
  exact ⟨s,a,d,b,h,m,v,z,xx,sa,base,nd,qt,dt,dq,tt,bh,nh,zonal_jacobian w dt tt bh,
    tm,(zonal_metric_iff w read).mpr tm,(zonal_response_iff w read).mpr tm,weight⟩

#print axioms zonal_cube_inverse
#print axioms zonal_metric_iff
#print axioms zonal_response_iff
#print axioms zonal_jacobian
#print axioms zonal_weight
#print axioms zonal_density
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
