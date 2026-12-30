import RHPolarContrast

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
variable {K L : X → X → X → Prop} {sign : Bool}


/-- Record the actual positive amplitude, its squared modulus and
    the diagonal used in its normalization. -/
def PolarContrastValue (Q : X → X → Prop) (e o : X)
    (K : X → X → X → Prop) (x a v m : X) :=
  K x x a ∧ Amplitude Q e o K x o v ∧ NormAt Q e o v m ∧
    ∀ z, Amplitude Q e o K x o z ↔ z = v

theorem polar_contrast_value (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (single : ∀ i j a b, K i j a → K i j b → SameRow Q a b)
    (diag : K x x a) (xo : K x o e) (oo : K o o e)
    (pos : ro_positive Q e o p) (pp : am_mul Q e o p p a)
    (pv : ro_positive Q e o v) (vv : am_mul Q e o v v m) (vp : am_mul Q e o v p e) :
    PolarContrastValue Q e o K x a v m := by
  have amp := polar_contrast_amplitude w diag xo oo pos pp vp
  refine ⟨diag,amp,⟨v,ro_self w pv.1,vv⟩,?_⟩
  intro z
  exact ⟨fun h => amplitude_unique w pin single h amp, fun h => h.symm ▸ amp⟩

/-- CDI 16, 33 and 34 in multiplicative form. With radius r, S = C r
    and q = ε S². The common density m = C⁶ = D⁻³ is the square of
    v = C³. The compact amplitude is v and the ball amplitude is p = 1/v.
    Both statements include the origin, where r and S vanish. -/
def PolarContrastAt (Q : X → X → Prop) (e o f : X) (K L : X → X → X → Prop)
    (sign : Bool) (x d q t c : X) :=
  ro_positive Q e o c ∧ am_mul Q e o c c t ∧ am_mul Q e o t d e ∧
    Amplitude Q e o (fun i j => hs_pair Q e o sign e i e j) x o c ∧
    NormAt Q e o c t ∧ IntrinsicSum Q q t e ∧
    ∃ r n i s b v m p a, ap_value Q e o x x n ∧
      ro_real_square Q e o r ∧ am_mul Q e o r r n ∧
      (∀ u, ro_real_square Q e o u → am_mul Q e o u u n → u = r) ∧
      hs_sign Q o sign n i ∧ IntrinsicSum Q e i d ∧ am_mul Q e o d q i ∧
      am_mul Q e o c r s ∧ ro_real_square Q e o s ∧ am_mul Q e o s s b ∧ hs_sign Q o sign b q ∧
      hs_cube Q e o c v ∧ ro_positive Q e o v ∧ am_mul Q e o v v m ∧
      hs_cube Q e o t m ∧ ro_positive Q e o m ∧
      hs_cube Q e o d a ∧ am_mul Q e o a m e ∧
      ro_positive Q e o p ∧ am_mul Q e o p p a ∧ am_mul Q e o v p e ∧
      PlaneDet Q e o f (ChartMetric Q e o sign x x) m ∧
      PlaneDet Q e o f (FirstResponse Q e o sign x x) m ∧
      (sign = true → PolarContrastValue Q e o K x a v m) ∧
      (sign = false → PolarContrastValue Q e o L x m p a)

theorem polar_contrast_at (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (read : hs_read Q e o sign e x e o q t) (diag : hs_pair Q e o sign e x e x d)
    (pd : ro_positive Q e o d) (pc : ro_positive Q e o c) (cc : am_mul Q e o c c t) :
    PolarContrastAt Q e o f K L sign x d q t c := by
  obtain ⟨n,i,xx,ni,ei⟩ := (hs_affine w).mp diag
  obtain ⟨_,qt,dt,dq⟩ := (zonal_coordinate w xx ni ei).mp read
  have td := am_reverse w dt
  obtain ⟨amp,norm⟩ := polar_contrast_origin w diag pc cc td
  obtain ⟨r,nr,rr,unique⟩ := shell_radius w pin xx
  obtain ⟨s,cr,_⟩ := am_total w (ad_axis w cc) r
  obtain ⟨b,tn,_⟩ := am_total w (ad_axis w td) n
  have ss := aq_quad w cc rr cr cr tn
  obtain ⟨u,tu,_⟩ := am_total w (ad_axis w td) i
  have ti := am_move w tu am_refl am_refl (am_rev (am_assoc w td dq am_one_left tu))
  obtain ⟨v,cv,rv⟩ := denominator_cube w (ad_axis w cc)
  have pv := cube_positive w cv pc
  obtain ⟨m,vv,_⟩ := am_total w rv v
  have tm := hs_cube_product w cv cv cc vv
  obtain ⟨a,da,_⟩ := denominator_cube w (hs_axis w diag)
  have am := zonal_cube_inverse w dt da tm
  obtain ⟨p,_,_,_,vp,pv',_⟩ := am_inverse w rv pv.2
  have pos := inverse_positive w pv vp
  have pp := polar_contrast_square_inverse w vv (am_reverse w am) vp
  have xo := ac_unit w (ap_null w (ra_origin w) x)
  have oo := ac_unit w (ap_zero w o)
  refine ⟨pc,cc,td,amp,norm,qt,r,n,i,s,b,v,m,p,a,xx,nr,rr,unique,ni,ei,dq,cr,
    ro_product w pc.1 nr cr,ss,hs_sign_scale w ni tn ti,cv,pv,vv,tm,
    cube_positive w tm (inverse_positive w pd dt),da,am,pos,pp,vp,
    (zonal_metric_iff w read).mpr tm,(zonal_response_iff w read).mpr tm,?_,?_⟩
  · rintro rfl
    exact polar_contrast_value w pin (compact_entries w k').2.1
      ((k' _ _ _).mpr ((hs_compact w).mpr ⟨d,diag,da⟩))
      ((k' _ _ _).mpr xo.1) ((k' _ _ _).mpr oo.1) pos pp pv vv vp
  rintro rfl
  exact polar_contrast_value w pin (partner_entries w l').2.1
    ((l' _ _ _).mpr ((hs_partner w).mpr ⟨d,a,diag,da,.inr am⟩))
    ((l' _ _ _).mpr xo.2) ((l' _ _ _).mpr oo.2) pv vv pos pp pv'

#print axioms PolarContrastValue
#print axioms polar_contrast_value
#print axioms PolarContrastAt
#print axioms polar_contrast_at
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
