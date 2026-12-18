import RHChartDifference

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
variable {R S : X → X → Prop} {sign : Bool} {N : X}

/-- The determinant of the inverse is a genuine reciprocal. At a zero
    denominator neither side has a witness. -/
theorem metric_det (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e y d) (dc : hs_cube Q e o d c) :
    PlaneDet Q e o f (ChartMetric Q e o sign x y) m ↔ am_mul Q e o c m e := by
  have rc := (cube_input w dc).2
  constructor
  · rintro ⟨u,v,eu,fv,uv⟩
    obtain ⟨r,cm,_⟩ := am_total w rc m
    have out := back_area w base uv eu.2 fv.2 dc cm
    exact am_move w cm am_refl am_refl (wa_unique w out (wa_unit w))
  intro cm
  have nc := fun h => am_one_live w ((am_zero w cm).mpr (.inl h))
  have nd := fun z => nc ((hs_cube_zero w dc).mpr z)
  obtain ⟨u,eu⟩ := metric_solve w base nd e
  obtain ⟨v,fv⟩ := metric_solve w base nd f
  obtain ⟨r,uv⟩ := wa_total w u v
  obtain ⟨s,cr,_⟩ := am_total w rc r
  have ef := back_area w base uv eu.2 fv.2 dc cr
  exact ⟨u,v,eu,fv,wa_compat w uv am_refl am_refl
    ((am_cancel w nc cr cm).mpr (wa_unique w ef (wa_unit w)))⟩

/-- The two signed determinants are reciprocal, independently of a
    choice of chart representatives. -/
theorem metric_inverse_area (w : rw_marked Q e o f M D P)
    (back : PlaneDet Q e o f (ChartBack Q e o sign x y) c) :
    PlaneDet Q e o f (ChartMetric Q e o sign x y) m ↔ am_mul Q e o c m e := by
  obtain ⟨d,base⟩ := hs_total w sign am_unit am_unit x y
  exact metric_det w base ((back_det w base).mp back)

/-- At the pole the inverse graph has no values. Away from the pole
    every input has a unique image on rows. -/
theorem metric_domain (w : rw_marked Q e o f M D P) (sign : Bool) (x y u : X) :
    (∃ v, ChartMetric Q e o sign x y u v ∧
      ∀ z, ChartMetric Q e o sign x y u z → SameRow Q v z) ↔
      ¬ hs_pair Q e o sign e x e y o := by
  constructor
  · rintro ⟨_,h,_⟩
    exact h.1
  intro live
  obtain ⟨d,base⟩ := hs_total w sign am_unit am_unit x y
  obtain ⟨v,h⟩ := metric_solve w base (fun z => live ((hs_zero w base).mp z)) u
  exact ⟨v,h,fun _ => metric_unique w h⟩

/-- The compact entry is the backward determinant. The partner is the
    forward determinant with the specified zero value at its pole. -/
theorem determinant_faces (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (x y a : X) :
    (K x y a ↔ PlaneDet Q e o f (ChartBack Q e o true x y) a) ∧
    (L x y a ↔ PlaneDet Q e o f (ChartMetric Q e o false x y) a ∨
      (hs_pair Q e o false e x e y o ∧ SameRow Q a o)) := by
  constructor
  · refine Iff.trans ((k' x y a).trans (hs_compact w)) ⟨?_,?_⟩
    · rintro ⟨d,base,cube⟩
      exact (back_det w base).mpr cube
    intro det
    obtain ⟨d,base⟩ := hs_total w true am_unit am_unit x y
    exact ⟨d,base,(back_det w base).mp det⟩
  refine Iff.trans ((l' x y a).trans (hs_partner w)) ⟨?_,?_⟩
  · rintro ⟨d,c,base,cube,inv⟩
    rcases inv with z|ca
    · exact .inr ⟨(hs_zero w base).mp ((hs_cube_zero w cube).mp z.1),z.2⟩
    exact .inl ((metric_det w base cube).mpr ca)
  rintro (det|zero)
  · obtain ⟨d,base⟩ := hs_total w false am_unit am_unit x y
    obtain ⟨c,cube,_⟩ := denominator_cube w (hs_axis w base)
    exact ⟨d,c,base,cube,.inr ((metric_det w base cube).mp det)⟩
  exact ⟨o,o,zero.1,⟨o,am_zero_left,am_zero_left⟩,.inl ⟨am_refl,zero.2⟩⟩

theorem metric_density (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e y d) (pd : ro_positive Q e o d) :
    ∃ m, PlaneDet Q e o f (ChartMetric Q e o sign x y) m ∧ ro_positive Q e o m ∧
      ∀ c, PlaneDet Q e o f (ChartBack Q e o sign x y) c → am_mul Q e o c m e := by
  obtain ⟨c,cube,rc⟩ := denominator_cube w (hs_axis w base)
  have pc := cube_positive w cube pd
  obtain ⟨m,_,_,_,cm,_⟩ := am_inverse w rc pc.2
  have hm := (metric_det w base cube).mpr cm
  exact ⟨m,hm,inverse_positive w pc cm,fun _ back => (metric_inverse_area w back).mp hm⟩

#print axioms metric_det
#print axioms metric_inverse_area
#print axioms metric_domain
#print axioms determinant_faces
#print axioms metric_density
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
