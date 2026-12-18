import RHGermScale


set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Suppose q=σs², t+q=1 and m=t³. Put g=1-m. For every
    2E=σg+g²W and squared radius R=(2s)²+s⁴A the construction
    gives 8E+s⁴V=3R. No logarithm or choice of W or A is needed. -/
theorem germ_expansion (w : rw_marked Q e o f M D P)
    (ss : am_mul Q e o s s i) (iq : hs_sign Q o sign i q)
    (qt : IntrinsicSum Q q t e) (tm : hs_cube Q e o t m) :
    ∃ g b k, IntrinsicSum Q m g e ∧ hs_sign Q o sign g b ∧ am_mul Q e o i i k ∧
    ∀ W, Aligned Q e W → ∃ h j l E u a F N,
      am_mul Q e o g g h ∧ am_mul Q e o h W j ∧ IntrinsicSum Q b j l ∧
      IntrinsicSum Q E E l ∧ IntrinsicSum Q s s u ∧ am_mul Q e o u u a ∧
      IntrinsicSum Q l l F ∧ IntrinsicSum Q F F N ∧
      ∀ A, Aligned Q e A → ∃ y R J D V z, am_mul Q e o k A y ∧ IntrinsicSum Q a y R ∧
        IntrinsicSum Q R R J ∧ IntrinsicSum Q J R D ∧ Aligned Q e V ∧
        am_mul Q e o k V z ∧ IntrinsicSum Q N z D := by
  have ri := am_closed w ss (ad_axis w ss)
  obtain ⟨k,ii,_⟩ := am_total w ri i
  obtain ⟨g,p,l,u,y,r,b,c,d,mg,pg,te,le,ky,yr,gb,ic,cd,rb⟩ :=
    germ_polynomial w ii iq qt tm
  obtain ⟨_,tt,_⟩ := tm
  have ru := an_sum_axis w (an_sum_axis w (ad_axis w tt) am_unit te) am_unit le
  have qq := signed_product_cancel w ri ri ii iq iq
  refine ⟨g,b,k,mg,gb,ii,?_⟩
  intro W rw
  obtain ⟨h,j,L,E,v,z,gg,hj,bj,el,rv,kz,lz⟩ :=
    germ_remainder w qq pg ru ky yr gb rb W rw
  obtain ⟨U,a,B,C,F,N,V,H,su,ua,ab,bc,lf,fn,rV,kh,nh⟩ :=
    germ_scale w ss ic cd rv kz lz
  exact ⟨h,j,L,E,U,a,F,N,gg,hj,bj,el,su,ua,lf,fn,germ_radius w ab bc rV kh nh⟩

#print axioms germ_expansion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
