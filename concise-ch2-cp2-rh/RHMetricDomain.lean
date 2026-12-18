import RHTangentForm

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

/-- A property of responses alone. Totality on live directions excludes
    poles, where a universal restriction on existing values would be vacuous. -/
def PositiveChart (Q : X → X → Prop) (e o : X) (sign : Bool) (x : X) :=
  ∀ u, ¬ SameRow Q u o → ∃ a, TangentPair Q e o sign x x u u a ∧ ro_positive Q e o a

theorem normal_direction (w : rw_marked Q e o f M D P) (x : X) :
    ∃ v a, ap_value Q e o v x o ∧ ap_value Q e o v v a ∧ ¬ SameRow Q a o := by
  rcases ro_cases w x with z|live
  · exact ⟨e,e,ap_compat w (ap_null w (ra_origin w) e) am_refl (am_rev z) am_refl,
      ap_scalar w am_unit,am_one_live w⟩
  obtain ⟨n,xx,_⟩ := ap_total w x x
  obtain ⟨v,⟨nz,_,vv,xv⟩,_⟩ := frame_complete w xx (fun h => live ((ah_anisotropic w xx).mp h))
  exact ⟨v,n,ap_swap w xv am_star_zero,vv,nz⟩

/-- On the perpendicular line the rank correction vanishes.
    In particular g(Dv,Dv)=D ⟨v,v⟩, with the sign of D still visible. -/
theorem normal_read (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e x d) (nd : ¬ SameRow Q d o)
    (vx : ap_value Q e o v x o) (vv : ap_value Q e o v v a)
    (dv : am_mul Q e o d v u) (da : am_mul Q e o d a b) :
    TangentPair Q e o sign x x u u b := by
  obtain ⟨i,si⟩ := hs_sign_total w sign o
  have ix : am_mul Q e o i x o :=
    am_move w am_zero_left (am_rev ((hs_sign_zero w si).mpr am_refl)) am_refl am_refl
  have tilt : Tilt Q e o sign x x v v :=
    ⟨i,o,⟨o,vx,si⟩,ix,((an_group w).reversible.toProbeSum.zero (ra_origin w) v).2⟩
  have first : FirstResponse Q e o sign x x u v :=
    (response_iff w).mpr ⟨fun h => nd (hs_unique w base h),d,v,base,tilt,dv⟩
  exact ⟨v,first,ap_swap w (ap_linear w vv dv da)
    (ac_star_product w (hs_adjoint w base base) (ah_symmetric w vv vv) da da)⟩

theorem positive_chart_iff (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e x d) :
    PositiveChart Q e o sign x ↔ ro_positive Q e o d := by
  constructor
  · intro pos
    obtain ⟨_,⟨_,unit,_⟩,_⟩ := pos e (am_one_live w)
    have nd := fun z => ((response_iff w).mp unit).1 ((hs_zero w base).mp z)
    obtain ⟨v,a,vx,vv,na⟩ := normal_direction w x
    have nv := fun z => na ((ah_anisotropic w vv).mpr z)
    obtain ⟨u,dv,_⟩ := am_total w (hs_axis w base) v
    obtain ⟨b,da,_⟩ := am_total w (hs_axis w base) a
    obtain ⟨_,h,ph⟩ := pos u (aq_live w dv nd nv)
    have bn := ro_transport w ph.1 (tangent_unique w h (normal_read w base nd vx vv dv da))
    exact ⟨ro_quot w (ro_diag w vv) bn na da,nd⟩
  intro pd u nu
  obtain ⟨_,h⟩ := tangent_total w base pd.2 u u
  exact ⟨_,h,tangent_positive w base pd nu h⟩

theorem chart_faces (w : rw_marked Q e o f M D P) (x : X) :
    PositiveChart Q e o true x ∧ (PositiveChart Q e o false x ↔ rball Q e o x) := by
  obtain ⟨_,plus⟩ := hs_total w true am_unit am_unit x x
  obtain ⟨_,minus⟩ := hs_total w false am_unit am_unit x x
  exact ⟨(positive_chart_iff w plus).mpr (compact_positive w plus),
    (positive_chart_iff w minus).trans (hs_ball w minus).symm⟩

#print axioms PositiveChart
#print axioms normal_direction
#print axioms normal_read
#print axioms positive_chart_iff
#print axioms chart_faces
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
