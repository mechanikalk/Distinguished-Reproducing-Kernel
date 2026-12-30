import RHPolarLimit
import RHPolarGerm
import RHPolarContrastNode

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
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C E F G H I J N R S T U V W Y Z : X}

/-- The measured radius, the two first coefficients and the volume
    belong to one normalization. J is the actual determinant of the
    first response. The last assertion describes the logarithmic rate
    away from the zero of the volume. -/
def PolarRadial (Q : X → X → Prop) (e o f : X) (sign : Bool) (x d q m c : X) :=
  ∃ r n s i t u j J p b k y z a,
    ap_value Q e o x x n ∧ ro_real_square Q e o r ∧ am_mul Q e o r r n ∧
    am_mul Q e o c r s ∧ am_mul Q e o s s i ∧ hs_sign Q o sign i q ∧
    hs_sign Q o sign s u ∧ IntrinsicSum Q u t o ∧ am_mul Q e o s t j ∧
    IntrinsicSum Q e j m ∧ PolarTangent Q e o c s t t c ∧
    (∀ v l, PolarTangent Q e o c s t v l →
      SameRow Q l c ∧ SameRow Q v t ∧ ∀ h, PolarSlope Q e o c r v l h ↔ SameRow Q h d) ∧
    PlaneDet Q e o f (FirstResponse Q e o sign x x) J ∧ hs_cube Q e o m J ∧
    PolarFactor Q e o r p ∧ hs_cube Q e o r p ∧
    am_mul Q e o p J b ∧ am_mul Q e o b d z ∧ am_mul Q e o m m k ∧ am_mul Q e o p k z ∧
    am_mul Q e o s i y ∧ am_mul Q e o y c z ∧ IntrinsicSum Q a a z ∧
    PolarVolume Q e o r J d a ∧ (SameRow Q a o ↔ SameRow Q r o) ∧
    (∀ h, PolarVolume Q e o r J d h ↔ SameRow Q h a) ∧
    (∃ l g h v, IntrinsicSum Q e c l ∧ ro_positive Q e o l ∧ IntrinsicSum Q z g y ∧
      am_mul Q e o l g h ∧ am_mul Q e o y i v ∧ hs_sign Q o sign v h ∧
      ∃ U B H A G I N Z, IntrinsicSum Q s s U ∧ hs_cube Q e o U Z ∧
        IntrinsicSum Q z z B ∧ IntrinsicSum Q B B H ∧ IntrinsicSum Q H H A ∧
        IntrinsicSum Q g g G ∧ IntrinsicSum Q G G I ∧ IntrinsicSum Q I I N ∧ IntrinsicSum Q A N Z) ∧
    (¬ SameRow Q r o → ∃ l v t₁ t₂ t₃ h,
      am_mul Q e o l r e ∧ am_mul Q e o l s c ∧ am_mul Q e o v c t ∧
      (sign = true → IntrinsicSum Q r v o) ∧ (sign = false → SameRow Q v r) ∧
      IntrinsicSum Q l l t₁ ∧ IntrinsicSum Q t₁ l t₂ ∧ IntrinsicSum Q t₂ v t₃ ∧
      IntrinsicSum Q h h t₃ ∧ PolarRate Q e o s c t z h ∧
      ∀ l, PolarRate Q e o s c t z l ↔ SameRow Q l h)

theorem polar_radial (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e x d)
    (contrast : PolarContrastAt Q e o f K L sign x d q m c) :
    PolarRadial Q e o f sign x d q m c := by
  obtain ⟨pc,cc,md,_,_,qm,r,n,_,s,i,_,J,_,_,xx,pr,rr,_,_,_,_,cr,_,ss,iq,
    _,_,_,mj,_,_,_,_,_,_,_,response,_⟩ := contrast
  have ar := ad_axis w rr
  obtain ⟨t,u,_,j,rt,su,ut,_,st,_,ej,jet⟩ := polar_turn w base xx rr cc md cr
  obtain ⟨p,b,k,y,z,a,rp,pj,bd,mm,pk,sy,yc,vol,aa,test,unique,zero⟩ :=
    polar_jacobian w cc md ar cr mj
  obtain ⟨i',ss',si'⟩ := sy
  have si := am_move w si' am_refl (am_congr w ss' ss am_refl am_refl) am_refl
  refine ⟨r,n,s,i,t,u,j,J,p,b,k,y,z,a,xx,pr,rr,cr,ss,iq,su,ut,st,ej,jet,?_,
    response,mj,(polar_factor_iff w ar).mpr rp,rp,pj,bd,mm,pk,si,yc,aa,vol,zero,?_,?_,
    fun nr => polar_drift w cr ar nr pc.2 rt su ut ⟨i,ss,si⟩ yc⟩
  · intro v l move
    have forced := polar_tangent_unique w pc.2 cc st ej move
    exact ⟨forced.1,forced.2,fun _ => polar_speed w cc md ar cr move⟩
  · intro h
    exact ⟨unique h,fun ha => (test h).mpr ((ag_rows w ha ha am_refl).mpr aa)⟩
  obtain ⟨l,g,h,v,ec,pl,zg,lg,yi,vh⟩ := polar_remainder w pc cc iq (an_swap w qm) yc
  exact ⟨l,g,h,v,ec,pl,zg,lg,yi,vh,polar_doubling w ss si zg⟩

#print axioms PolarRadial
#print axioms polar_radial
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
