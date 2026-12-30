import RHChartProbe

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

/-- Area of the two tilted basis columns. This computation only uses
    the evaluation, the two coordinates of x and bilinearity of area. -/
theorem tilt_basis (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e y d)
    (eu : Tilt Q e o sign x y e u) (fv : Tilt Q e o sign x y f v) : wa Q e f o u v d := by
  obtain ⟨a,i,pa,ax,ei⟩ := eu
  obtain ⟨b,j,pb,bx,fj⟩ := fv
  obtain ⟨p,q,k,rp,rq,qf,pk⟩ := av_coordinates w x
  obtain ⟨xe,xf⟩ := ap_coordinates w pk qf rp
  obtain ⟨s,ap,_⟩ := am_total w (ad_axis w ax) p
  obtain ⟨t,bq,_⟩ := am_total w (ad_axis w bx) q
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨r,st⟩ := add s t
  have pr := signed_sum w
    (signed_scale w pa (am_one_right w rp) (aq_comm w ap rp))
    (signed_scale w pb qf (aq_comm w bq rq)) pk st
  obtain ⟨l,es⟩ := add e s
  have lt := defect_assoc w es st (signed_base w base pr)
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have ux := wa_add w (wa_second w xf)
    (wa_scale w (wa_self w x) ax (am_zero_right w (ad_axis w ax))) ei (zero q).2
  have uf := wa_add w (wa_unit w) (wa_scale w (wa_first w xe) ax ap) ei es
  exact area_right w uf (area_scale_right w ux bx bq) fj lt

theorem tilt_area (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e y d) (uv : wa Q e f o u v a)
    (up : Tilt Q e o sign x y u p) (vq : Tilt Q e o sign x y v q)
    (da : am_mul Q e o d a b) : wa Q e f o p q b := by
  obtain ⟨i,ei⟩ := tilt_total w sign x y e
  obtain ⟨j,fj⟩ := tilt_total w sign x y f
  have det : PlaneDet Q e o f (Tilt Q e o sign x y) d :=
    ⟨i,j,ei,fj,tilt_basis w base ei fj⟩
  exact area_all w det (fun _ _ _ _ _ _ => tilt_linear w) uv up vq da

/-- Multiply both tilted columns by the same affine denominator.
    The graph makes sense also when the denominator vanishes. -/
def ChartBack (Q : X → X → Prop) (e o : X) (sign : Bool) (x y u v : X) :=
  ∃ d z, hs_pair Q e o sign e x e y d ∧ Tilt Q e o sign x y u z ∧ am_mul Q e o d z v

theorem back_total (w : rw_marked Q e o f M D P) (sign : Bool) (x y u : X) :
    ∃ v, ChartBack Q e o sign x y u v := by
  obtain ⟨d,base⟩ := hs_total w sign am_unit am_unit x y
  obtain ⟨z,uz⟩ := tilt_total w sign x y u
  obtain ⟨v,dz,_⟩ := am_total w (hs_axis w base) z
  exact ⟨v,d,z,base,uz,dz⟩

theorem back_area (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e y d) (uv : wa Q e f o u v a)
    (up : ChartBack Q e o sign x y u p) (vq : ChartBack Q e o sign x y v q)
    (cube : hs_cube Q e o d c) (ca : am_mul Q e o c a b) : wa Q e f o p q b := by
  obtain ⟨_,i,base₁,ui,di⟩ := up
  obtain ⟨_,j,base₂,vj,dj⟩ := vq
  obtain ⟨z,dd,dz⟩ := cube
  have rd := hs_axis w base
  obtain ⟨l,da,_⟩ := am_total w rd a
  obtain ⟨m,dl,_⟩ := am_total w rd l
  obtain ⟨n,dm,_⟩ := am_total w rd m
  have ij := tilt_area w base uv ui vj da
  have pj := wa_scale w ij (am_move w di (hs_unique w base₁ base) am_refl am_refl) dl
  have nb := am_assoc w dz (am_compose w dd da dl) ca dm
  exact area_scale_right w pj (am_move w dj (hs_unique w base₂ base) am_refl am_refl)
    (am_move w dm am_refl am_refl (am_rev nb))

/-- A determinant at an arbitrary mixed pair, even at a zero entry. -/
theorem back_det (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e y d) :
    PlaneDet Q e o f (ChartBack Q e o sign x y) c ↔ hs_cube Q e o d c := by
  constructor
  · rintro ⟨u,v,eu,fv,uv⟩
    obtain ⟨n,cn,rn⟩ := denominator_cube w (hs_axis w base)
    have nc := wa_unique w (back_area w base (wa_unit w) eu fv cn (am_one_right w rn)) uv
    obtain ⟨z,dd,dz⟩ := cn
    exact ⟨z,dd,am_move w dz am_refl am_refl nc⟩
  intro dc
  obtain ⟨u,eu⟩ := back_total w sign x y e
  obtain ⟨v,fv⟩ := back_total w sign x y f
  exact ⟨u,v,eu,fv,back_area w base (wa_unit w) eu fv dc (am_one_right w (cube_input w dc).2)⟩

#print axioms tilt_basis
#print axioms tilt_area
#print axioms ChartBack
#print axioms back_total
#print axioms back_area
#print axioms back_det
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
