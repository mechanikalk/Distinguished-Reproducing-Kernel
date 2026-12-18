import RHGaugeMomentTrace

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

variable {g h : X} {U V W Z : X × X}
variable {A B : (X × X) → (X × X) → Prop} {R : X → X → Prop}

/-- A skew action of the affine stabilizer on the recovered plane. -/
def GaugeMomentPlaneSkew (Q : X → X → Prop) (e o : X) (R : X → X → Prop) :=
  ∀ x y u v a b, R x y → R u v → ap_value Q e o y u a → ap_value Q e o x v b →
    IntrinsicSum Q a b o

/-- Infinitesimal action on the affine plane, with zero velocity in
    the base line. This same lift works with either signed pairing. -/
def GaugeMomentLift (Q : X → X → Prop) (e o : X) (R : X → X → Prop) (U V : X × X) :=
  Aligned Q e U.1 ∧ SameRow Q V.1 o ∧ R U.2 V.2

theorem gauge_moment_lift (w : rw_marked Q e o f M D P)
    (all : ∀ x, ∃ y, R x y) :
    hs_defined Q e (GaugeMomentLift Q e o R) ∧
      ∀ U V, GaugeMomentLift Q e o R U V → Aligned Q e V.1 := by
  constructor
  · intro U ru
    obtain ⟨y,xy⟩ := all U.2
    exact ⟨(o,y),ru,am_refl,xy⟩
  exact fun _ _ h => am_along (am_null w) (am_rev h.2.1)

theorem gauge_moment_signed_zero (w : rw_marked Q e o f M D P)
    (ap : hs_sign Q o sign a p) (bq : hs_sign Q o sign b q)
    (ab : IntrinsicSum Q a b o) : IntrinsicSum Q p q o := by
  obtain ⟨z,pq,zo⟩ := hp_sign_sum w ap bq ab
  exact (ag_rows w am_refl am_refl ((hs_sign_zero w zo).mp am_refl)).mp pq

theorem gauge_moment_lift_skew (w : rw_marked Q e o f M D P)
    (sk : GaugeMomentPlaneSkew Q e o R) (sign : Bool) :
    GaugeSkew Q e o sign (GaugeMomentLift Q e o R) := by
  rintro U V W Z a b ⟨_,vo,uv⟩ ⟨_,zo,wz⟩ ⟨_,_,p,k,_,mul,vw,pk,add⟩
    ⟨_,_,q,l,star,prod,uz,ql,sum⟩
  have first := (am_zero w mul).mpr (.inl vo)
  have second := (am_zero w prod).mpr (.inr (am_star_congr w star am_star_zero zo))
  have ka := (rc_add_zero w first).mp (an_swap w add)
  have lb := (rc_add_zero w second).mp (an_swap w sum)
  exact (ag_rows w ka lb am_refl).mp (gauge_moment_signed_zero w pk ql (sk _ _ _ _ _ _ uv wz vw uz))

/-- CDI 96. If y = R x, n = ⟨y,x⟩ and a = ε n, the affine
    stabilizer moment solves m D = i a. -/
theorem gauge_moment_affine (w : rw_marked Q e o f M D P)
    (sk : GaugeMomentPlaneSkew Q e o R) (xy : R x y)
    (xx : hs_pair Q e o sign e x e x d) (yx : ap_value Q e o y x n)
    (na : hs_sign Q o sign n a) :
    GaugeMoment Q e o sign i (GaugeMomentLift Q e o R) (e,x) m ↔
      ¬ SameRow Q d o ∧ ∃ b, am_mul Q e o i a b ∧ am_mul Q e o m d b := by
  have act : GaugeMomentLift Q e o R (e,x) (o,y) := ⟨am_unit,am_refl,xy⟩
  have probe : hs_form Q e o sign (o,y) (e,x) a :=
    ⟨e,o,n,a,am_star_one,am_zero_left,yx,na,
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) a).1⟩
  exact gauge_moment_at w (gauge_moment_lift_skew w sk sign) act xx probe

/-- Multiplication by a skew scalar is a skew action on the plane. -/
theorem gauge_moment_scalar_skew (w : rw_marked Q e o f M D P)
    (jk : am_star Q e o j k) (neg : IntrinsicSum Q j k o) :
    GaugeMomentPlaneSkew Q e o (am_mul Q e o j) := by
  intro x y u v a b xy uv yu xv
  obtain ⟨p,xu,_⟩ := ap_total w x u
  obtain ⟨q,jp,_⟩ := am_total w (ad_axis w xy) p
  obtain ⟨r,kp,_⟩ := am_total w (am_star_axis w (am_star_rev w jk)) p
  have qa := ap_unique w (ap_linear w xu xy jp) yu
  have rb := ap_unique w (ah_right w xu jk uv (aq_comm w kp xu.1)) xv
  exact (ag_rows w qa rb am_refl).mp (ad_right w (an_group w) neg jp kp am_zero_left)

#print axioms GaugeMomentPlaneSkew
#print axioms GaugeMomentLift
#print axioms gauge_moment_lift
#print axioms gauge_moment_signed_zero
#print axioms gauge_moment_lift_skew
#print axioms gauge_moment_affine
#print axioms gauge_moment_scalar_skew
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
