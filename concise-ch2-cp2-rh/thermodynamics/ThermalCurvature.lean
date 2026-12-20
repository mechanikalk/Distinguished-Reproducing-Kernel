import RHCurvatureTensor
import RHMetricDomain
import ThermalShell

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

/-- The negative curvature component in the radial vector and a
    perpendicular unit, on the ball face. -/
def ResponseShell (Q : X → X → Prop) (e o : X) (L : X → X → X → Prop) (d j : X) : Prop :=
  ∃ y u s, rball Q e o y ∧ L y y d ∧ ap_value Q e o u u e ∧ ap_value Q e o u y o ∧
    CurvatureTensor Q e o false y y y y u u s ∧ IntrinsicSum Q j s o

/-- Normalize a nonzero perpendicular vector at an arbitrary point. -/
theorem thermal_normal (w : rw_marked Q e o f M D P) (y : X) :
    ∃ u, ap_value Q e o u u e ∧ ap_value Q e o u y o := by
  obtain ⟨v,a,vy,vv,na⟩ := normal_direction w y
  obtain ⟨p,star,pp⟩ := ro_diag w vv
  have rp := ad_axis w pp
  have np := fun z => na ((am_zero w pp).mpr (.inl z))
  obtain ⟨u,pu⟩ := divide_vector w rp np v
  obtain ⟨r,uy,_⟩ := ap_total w u y
  obtain ⟨_,pr,_⟩ := am_total w rp r
  have rz := ((am_zero w pr).mp (ap_unique w (ap_linear w uy pu pr) vy)).resolve_left np
  obtain ⟨q,uu,_⟩ := ap_total w u u
  obtain ⟨k,pq,_⟩ := am_total w rp q
  obtain ⟨_,pk,_⟩ := am_total w rp k
  have eq := ap_unique w (aq_second w (ap_linear w uu pu pq) star pu pk) vv
  have qe := (am_cancel w np pq (am_one_right w rp)).mpr ((am_cancel w np pk pp).mpr eq)
  exact ⟨u,ap_compat w uu am_refl am_refl qe,ap_compat w uy am_refl am_refl rz⟩

/-- Every perpendicular unit has the same tangent reading. Its mixed
    reading with the radial vector vanishes before taking curvature. -/
theorem thermal_transverse (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o false e y e y t) (th : am_mul Q e o t h e)
    (uu : ap_value Q e o u u e) (uy : ap_value Q e o u y o) :
    TangentPair Q e o false y y u u h ∧ TangentPair Q e o false y y u y o := by
  have nt := fun z => am_one_live w ((am_zero w th).mpr (.inl z))
  have rh := ad_axis w (am_reverse w th)
  obtain ⟨p,hu,_⟩ := am_total w rh u
  obtain ⟨_,tp,_⟩ := am_total w (ad_axis w th) p
  have tu := am_move w tp am_refl am_refl (am_rev (am_assoc w th hu am_one_left tp))
  have py := ap_linear w uy hu (am_zero_right w rh)
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have tilt : Tilt Q e o false y y p p :=
    ⟨o,o,⟨o,py,(zero o).2⟩,am_zero_left,(zero p).2⟩
  have first : FirstResponse Q e o false y y u p :=
    (response_iff w).mpr ⟨fun hit => nt (hs_unique w base hit),t,p,base,tilt,tu⟩
  exact ⟨⟨p,first,ap_linear w uu hu (am_one_right w rh)⟩,p,first,py⟩

/-- The radial vector itself, without a unit rescaling, reads h² q. -/
theorem thermal_radial (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o false e y e y t) (th : am_mul Q e o t h e)
    (yy : ap_value Q e o y y q) (qt : IntrinsicSum Q q t e)
    (hh : am_mul Q e o h h c) (cq : am_mul Q e o c q r) :
    TangentPair Q e o false y y y y r := by
  have nt := fun z => am_one_live w ((am_zero w th).mpr (.inl z))
  obtain ⟨a,read⟩ := tangent_total w base nt y y
  obtain ⟨b,qq,_⟩ := am_total w yy.1 q
  obtain ⟨n,neg⟩ := hs_sign_total w false b
  have rt := ad_axis w th
  obtain ⟨k,tt,_⟩ := am_total w rt t
  obtain ⟨i,ka,_⟩ := am_total w (am_closed w tt rt) a
  obtain ⟨p,tq,_⟩ := am_total w rt q
  have left := tangent_formula w base read yy yy yy qq neg tt ka tq
  have right := ad_right w (an_group w) (an_swap w qt) tq qq am_one_left
  have iq := (an_group w).cancel (an_swap w left) (an_swap w (ro_back w right neg)) am_refl
  have kc := aq_quad w th th tt hh am_one_left
  have ar := am_assoc w (am_reverse w kc) (am_move w ka am_refl am_refl iq) am_one_left cq
  obtain ⟨v,first,vy⟩ := read
  exact ⟨v,first,ap_compat w vy am_refl am_refl ar⟩

/-- The connection variation determines the negative product of the two
    readings, in every transverse unit direction. -/
theorem thermal_section (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o false e y e y t) (th : am_mul Q e o t h e)
    (yy : ap_value Q e o y y q) (qt : IntrinsicSum Q q t e)
    (hh : am_mul Q e o h h c) (cq : am_mul Q e o c q r) (hr : am_mul Q e o h r j)
    (uu : ap_value Q e o u u e) (uy : ap_value Q e o u y o) :
    CurvatureTensor Q e o false y y y y u u s ↔ IntrinsicSum Q j s o := by
  have radial := thermal_radial w base th yy qt hh cq
  obtain ⟨transverse,mixed⟩ := thermal_transverse w base th uu uy
  have rh := aq_comm w hr (tangent_axis w radial)
  refine (tensor_bisection w radial transverse mixed).trans ⟨?_,?_⟩
  · rintro ⟨i,k,z,prod,norm,add,neg⟩
    have kz := (norm_zero w norm).mpr am_refl
    have zj := am_trans (am_rev ((rc_add_zero w kz).mp add))
      (am_congr w prod rh am_refl am_refl)
    exact (ag_rows w zj am_refl am_refl).mp neg
  intro neg
  exact ⟨j,o,j,rh,⟨o,am_star_zero,am_zero_left⟩,
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) j).2,neg⟩

/-- On matching diagonals the curvature test and the shell difference
    pick out one row. The partner point and the transverse unit may vary. -/
theorem thermal_curvature (w : rw_marked Q e o f M D P)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ht : am_mul Q e o h t e) (qt : IntrinsicSum Q q t e)
    (yy : ap_value Q e o y y q) (ly : L y y d) (ball : rball Q e o y)
    (er : IntrinsicSum Q e r h) (hq : am_mul Q e o h q r)
    (hh : am_mul Q e o h h c) (cr : am_mul Q e o c r j) :
    ∃ p, IntrinsicSum Q h p c ∧ am_mul Q e o h p j ∧
      (∀ z u, L z z d → ap_value Q e o u u e → ap_value Q e o u z o →
        TangentPair Q e o false z z z z p ∧ TangentPair Q e o false z z u u h ∧
        ∀ s, CurvatureTensor Q e o false z z z z u u s ↔ IntrinsicSum Q j s o) ∧
      ∀ b, ResponseShell Q e o L d b ↔ SameRow Q b j := by
  have rh := ad_axis w ht
  obtain ⟨p,hr,_⟩ := am_total w rh r
  obtain ⟨_,hp,_⟩ := am_total w rh p
  have hj := am_move w hp am_refl am_refl (am_rev (am_assoc w hh hr cr hp))
  have cq := am_compose w hh hq hr
  have th := am_reverse w ht
  have law : ∀ z u, L z z d → ap_value Q e o u u e → ap_value Q e o u z o →
      TangentPair Q e o false z z z z p ∧ TangentPair Q e o false z z u u h ∧
      ∀ s, CurvatureTensor Q e o false z z z z u u s ↔ IntrinsicSum Q j s o := by
    intro z u lz uu uz
    have zz := hs_single_diagonal w (.inr l') ⟨d,ly,lz⟩ yy
    have base := (shell_equations (p:=e) w zz).2.mpr (an_swap w qt)
    exact ⟨thermal_radial w base th zz qt hh cq,(thermal_transverse w base th uu uz).1,
      fun _ => thermal_section w base th zz qt hh cq hj uu uz⟩
  refine ⟨p,ag_distrib w er (am_one_right w rh) hr hh,hj,law,?_⟩
  intro b
  constructor
  · rintro ⟨z,u,s,_,lz,uu,uz,curve,bs⟩
    have js := ((law z u lz uu uz).2.2 s).mp curve
    exact (an_group w).cancel (an_swap w bs) (an_swap w js) am_refl
  intro bj
  obtain ⟨u,uu,uy⟩ := thermal_normal w y
  obtain ⟨s,js⟩ := (an_group w).reversible.onto j o
  have curve := ((law y u ly uu uy).2.2 s).mpr js
  exact ⟨y,u,s,ball,ly,uu,uy,curve,(ag_rows w (am_rev bj) am_refl am_refl).mp js⟩

#print axioms ResponseShell
#print axioms thermal_normal
#print axioms thermal_transverse
#print axioms thermal_radial
#print axioms thermal_section
#print axioms thermal_curvature
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
