import RHPolarRadius
import RHRadialDensity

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

/-- The bound on the ball refers to the rate of the volume of the
    selected partner itself. Every positive threshold is attained from
    below at a nonzero point, and every rate there obeys the bound. -/
def PolarBallRates (Q : X → X → Prop) (e o f : X) (L : X → X → X → Prop) :=
  ∀ i t, IntrinsicSum Q e e i → ro_positive Q e o t →
    ∃ b, ro_positive Q e o b ∧
      (∃ x d, rball Q e o x ∧ ¬ SameRow Q x o ∧ hs_pair Q e o false e x e x d ∧ ro_less Q e o d b) ∧
      ∀ x d, rball Q e o x → ¬ SameRow Q x o → hs_pair Q e o false e x e x d →
        ro_less Q e o d b →
        ∃ r n c s v J a z h, ap_value Q e o x x n ∧ ro_positive Q e o r ∧
          am_mul Q e o r r n ∧ ro_positive Q e o c ∧ am_mul Q e o c r s ∧
          SameRow Q v s ∧ L x x J ∧ PlaneDet Q e o f (FirstResponse Q e o false x x) J ∧
          PolarVolume Q e o r J d a ∧ IntrinsicSum Q a a z ∧ PolarRate Q e o s c v z h ∧
          ∀ H, PolarRate Q e o s c v z H →
            ∃ u, IntrinsicSum Q i u H ∧ ro_positive Q e o u ∧ ro_less Q e o u t

theorem polar_ball (w : rw_marked Q e o f M D P)
    (laws : PolarContrastLaws Q e o f K L)
    (partner : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    PolarBallRates Q e o f L := by
  intro i tol two pt
  obtain ⟨approach,limit⟩ := polar_limit w
  obtain ⟨b,pb,bound⟩ := limit i tol two pt
  obtain ⟨x,d,bx,nx,base,_,db⟩ := approach b pb
  refine ⟨b,pb,⟨x,d,bx,nx,base,db⟩,?_⟩
  intro x d bx nx base db
  obtain ⟨_,q,m,c,_,_,one,_,_,data⟩ := (laws false x).mp (fun _ => bx)
  obtain rfl := (one d).mp base
  obtain ⟨r,n,s,_,v,u,_,J,_,_,_,_,z,a,xx,pr,rr,cr,_,_,su,uv,_,_,_,_,response,
    _,_,_,_,_,_,_,_,_,aa,vol,_,_,_,rate⟩ := polar_radial w base data
  have nr := fun rz => nx ((ah_anisotropic w xx).mp ((am_zero w rr).mpr (.inl rz)))
  obtain ⟨l,v',p,q',k,h,lr,_,_,_,rv,ll,pl,qv,hh,jet,all⟩ := rate nr
  have qr := (ag_rows w am_refl (rv rfl) am_refl).mp qv
  have vs := an_unique w uv (an_swap w su)
  refine ⟨r,n,c,s,v,J,a,z,h,xx,⟨pr,nr⟩,rr,data.1,cr,vs,
    (partner_density w partner bx).mpr response,response,vol,aa,jet,?_⟩
  intro H rate'
  have same := (all H).mp rate'
  exact bound x n _ r l p q' k H bx xx base pr rr lr ll pl qr
    ((ag_rows w same same am_refl).mpr hh) db

#print axioms PolarBallRates
#print axioms polar_ball
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
