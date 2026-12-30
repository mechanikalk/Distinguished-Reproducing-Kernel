import RHLiveDepthRange
import RHPolarContrastAt

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f x y z c d k : X} {K L : X → X → X → Prop}

/-- C³ is the positive reciprocal of the returned partner amplitude. -/
theorem live_depth_value (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (bx : rball Q e o x)
    (xc : Amplitude Q e o (fun i j => hs_pair Q e o false e i e j) x o c) :
    ∃ v p, hs_cube Q e o c v ∧ ro_positive Q e o v ∧ am_mul Q e o v p e ∧
      (∀ u, Amplitude Q e o L x o u ↔ u = p) := by
  obtain ⟨pc,q,t,h,cc⟩ := live_depth_data w pin bx xc
  obtain ⟨d,diag⟩ := hs_total w false am_unit am_unit x x
  have full := polar_contrast_at w pin k' l' h diag ((hs_ball w diag).mp bx) pc cc
  obtain ⟨_,_,_,_,_,_,r,n,i,s,b,v,m,p,a,fields⟩ := full
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,cv,pv,_,_,_,_,_,_,_,vp,_,_,_,partner⟩ := fields
  exact ⟨v,p,cv,pv,vp,(partner rfl).2.2.2⟩

/-- The multiplicative form of radial contrast additivity (CDI 293).
    For every realizing point z, the cubic and the actual normalized
    partner amplitude both multiply, including when either input is zero depth. -/
theorem live_depth_contrast (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (bx : rball Q e o x) (by' : rball Q e o y) (bz : rball Q e o z)
    (xc : Amplitude Q e o (fun i j => hs_pair Q e o false e i e j) x o c)
    (yd : Amplitude Q e o (fun i j => hs_pair Q e o false e i e j) y o d)
    (zk : Amplitude Q e o (fun i j => hs_pair Q e o false e i e j) z o k)
    (cd : am_mul Q e o c d k) :
    ∃ a b g p q r, hs_cube Q e o c a ∧ hs_cube Q e o d b ∧ hs_cube Q e o k g ∧
      am_mul Q e o a b g ∧ am_mul Q e o a p e ∧ am_mul Q e o b q e ∧ am_mul Q e o g r e ∧
      (∀ u, Amplitude Q e o L x o u ↔ u = p) ∧ (∀ u, Amplitude Q e o L y o u ↔ u = q) ∧
      (∀ u, Amplitude Q e o L z o u ↔ u = r) ∧ am_mul Q e o p q r := by
  obtain ⟨a,p,ca,_,ap,xp⟩ := live_depth_value w pin k' l' bx xc
  obtain ⟨b,q,db,_,bq,yq⟩ := live_depth_value w pin k' l' by' yd
  obtain ⟨g,r,kg,pg,gr,zr⟩ := live_depth_value w pin k' l' bz zk
  obtain ⟨m,ab,_⟩ := am_total w (ad_axis w ap) b
  have abg := am_move w ab am_refl am_refl (cube_same w (hs_cube_product w ca db cd ab) kg)
  obtain ⟨n,pq,_⟩ := am_total w (ad_axis w (am_reverse w ap)) q
  have gn := aq_quad w ap bq abg pq am_one_left
  exact ⟨a,b,g,p,q,r,ca,db,kg,abg,ap,bq,gr,xp,yq,zr,
    am_move w pq am_refl am_refl ((am_cancel w pg.2 gn gr).mpr am_refl)⟩

#print axioms live_depth_value
#print axioms live_depth_contrast
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
