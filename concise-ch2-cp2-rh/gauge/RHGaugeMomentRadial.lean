import RHGaugeMomentCentral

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

/-- For each turn the unique signed central action has the given
    moment m. Both the scalar quotient and the three-column trace
    determine it, including when the point is the origin. -/
def GaugeMomentReading (Q : X → X → Prop) (e o f : X) (sign : Bool) (x m : X) :=
  ∀ i, Turn Q e o i →
    ∃ j, GaugeMomentCenter Q e o sign i j ∧
      (∀ l, GaugeMomentCenter Q e o sign i l → l = j) ∧
      (∃ k, IntrinsicSum Q i k o ∧ hs_sign Q o sign k j) ∧
      GaugeSkew Q e o sign (GaugeMomentLift Q e o (am_mul Q e o j)) ∧
      (∀ z, GaugeMoment Q e o sign i (GaugeMomentLift Q e o (am_mul Q e o j)) (e,x) z ↔ z = m) ∧
      ∀ z, (∃ p, CarrierTrace Q e o f
        (Chain (Projector Q e o sign (e,x)) (GaugeMomentLift Q e o (am_mul Q e o j))) p ∧
        am_mul Q e o i p z) ↔ z = m

theorem gauge_moment_reading (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (diag : hs_pair Q e o sign e x e x d) (nd : ¬ SameRow Q d o)
    (xx : ap_value Q e o x x n) (md : am_mul Q e o m d n) :
    GaugeMomentReading Q e o f sign x m := by
  unfold GaugeMomentReading
  intro i hi
  obtain ⟨j,cen,unique,neg⟩ := gauge_moment_center w pin hi sign
  obtain ⟨rj,skew⟩ := gauge_moment_center_skew w hi cen
  have sk := gauge_moment_lift_skew w skew sign
  have total (y : X) : ∃ z, am_mul Q e o j y z := by
    obtain ⟨z,yz,_⟩ := am_total w rj y
    exact ⟨z,yz⟩
  obtain ⟨all,out⟩ := gauge_moment_lift w total
  have exactAt (z : X) :
      GaugeMoment Q e o sign i (GaugeMomentLift Q e o (am_mul Q e o j)) (e,x) z ↔ z = m := by
    have read := (gauge_moment_central w hi cen diag xx).mpr ⟨nd,md⟩
    exact ⟨fun h => gauge_moment_unique w pin sk h read,fun h => h.symm ▸ read⟩
  refine ⟨j,cen,unique,neg,sk,exactAt,?_⟩
  intro z
  exact (gauge_moment_trace (U:=(e,x)) w pin hi all out sk diag nd).symm.trans (exactAt z)

/-- CDI 97. The same recovered S = C ρ from the kernel contrast
    gives m = S², m D = ρ² and q = ε m on both faces. The moment is
    selected before the turn is quantified. -/
def GaugeMomentRadial (Q : X → X → Prop) (e o f : X) (K L : X → X → X → Prop)
    (sign : Bool) (x : X) :=
  ∃ d q t c r n a s m, hs_pair Q e o sign e x e x d ∧ hs_read Q e o sign e x e o q t ∧
    PolarContrastAt Q e o f K L sign x d q t c ∧
    ap_value Q e o x x n ∧ ro_real_square Q e o r ∧ am_mul Q e o r r n ∧
    hs_sign Q o sign n a ∧ IntrinsicSum Q e a d ∧ ro_positive Q e o d ∧
    am_mul Q e o c r s ∧ ro_real_square Q e o s ∧ am_mul Q e o s s m ∧
    ro_real_square Q e o m ∧ hs_sign Q o sign m q ∧ am_mul Q e o m d n ∧
    GaugeMomentReading Q e o f sign x m

theorem gauge_moment_radial (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (diag : hs_pair Q e o sign e x e x d) (read : hs_read Q e o sign e x e o q t)
    (law : PolarContrastAt Q e o f K L sign x d q t c) :
    GaugeMomentRadial Q e o f K L sign x := by
  have save := law
  obtain ⟨pc,cc,td,_,_,_,r,n,a,s,m,_,_,_,_,xx,nr,rr,_,na,ea,_,cr,ns,ss,mq,_⟩ := law
  have pd := (polar_contrast_domain w diag pc cc td).1
  obtain ⟨b,tn,_⟩ := am_total w (ad_axis w td) n
  have bm := am_congr w (aq_quad w cc rr cr cr tn) ss am_refl am_refl
  have dm := contact_path w (am_reverse w td) (am_move w tn am_refl am_refl bm) am_one_left
  have md := aq_comm w dm (am_closed w ss (ad_axis w ss))
  exact ⟨d,q,t,c,r,n,a,s,m,diag,read,save,xx,nr,rr,na,ea,pd,cr,ns,ss,
    ro_product w ns ns ss,mq,md,gauge_moment_reading w pin diag pd.2 xx md⟩

#print axioms GaugeMomentReading
#print axioms gauge_moment_reading
#print axioms GaugeMomentRadial
#print axioms gauge_moment_radial
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
