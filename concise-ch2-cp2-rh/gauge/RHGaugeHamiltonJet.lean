import RHGaugeMoment
import RHPolarConnection

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

variable {sign : Bool}
variable {U V W Z : X × X}
variable {A : (X × X) → (X × X) → Prop}

/-- The affine fundamental vector u is the coefficient after dividing
    the moved lift by its leading entry: V = V₀ (1,x) + (0,u). -/
def GaugeHamiltonField (Q : X → X → Prop) (e o x : X) (V : X × X) (u : X) :=
  ∃ y, am_mul Q e o V.1 x y ∧ IntrinsicSum Q y u V.2

/-- For S = (1,x), J = (0,j), V = A S and W = A J, write
    H(V,S) = r B. The first coefficient t in the direction j satisfies
    t B + r dB = H(W,S) + H(V,J). The moment and its derivative are
    i r and i t. The signed form H has leading coefficient +1. -/
def GaugeHamiltonJet (Q : X → X → Prop) (e o : X) (sign : Bool) (i : X)
    (A : (X × X) → (X × X) → Prop) (x u j m p : X) :=
  ∃ V W d a r t b c g h k l y n,
    A (e,x) V ∧ A (o,j) W ∧ GaugeHamiltonField Q e o x V u ∧
    hs_pair Q e o sign e x e x d ∧ ro_positive Q e o d ∧
    hs_form Q e o sign V (e,x) a ∧ am_mul Q e o r d a ∧ am_mul Q e o i r m ∧
    hs_form Q e o sign W (e,x) b ∧ hs_form Q e o sign V (o,j) c ∧ IntrinsicSum Q b c g ∧
    SignedProbe Q e o sign j x h ∧ SignedProbe Q e o sign x j k ∧ IntrinsicSum Q h k l ∧
    am_mul Q e o d t y ∧ am_mul Q e o r l n ∧ IntrinsicSum Q y n g ∧ am_mul Q e o i t p

theorem gauge_hamilton_field (w : rw_marked Q e o f M D P)
    (rv : Aligned Q e V.1) (x : X) : ∃ u, GaugeHamiltonField Q e o x V u := by
  obtain ⟨y,vy,_⟩ := am_total w rv x
  obtain ⟨u,yu⟩ := (an_group w).reversible.onto y V.2
  exact ⟨u,y,vy,yu⟩

theorem gauge_hamilton_build (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (base : hs_pair Q e o sign e x e x d) (pd : ro_positive Q e o d)
    (av : A (e,x) V) (aw : A (o,j) W) (rw : Aligned Q e W.1)
    (field : GaugeHamiltonField Q e o x V u) :
    ∃ m p, GaugeHamiltonJet Q e o sign i A x u j m p := by
  have add := (an_group w).reversible.toProbeSum.total
  have rd := hs_axis w base
  have rv : Aligned Q e V.1 := by
    obtain ⟨_,vx,_⟩ := field
    exact ad_axis w vx
  obtain ⟨a,vs⟩ := hs_total w sign rv am_unit V.2 x
  obtain ⟨r,rd'⟩ := ap_divide w rd (hs_axis w vs) pd.2
  obtain ⟨m,ir,_⟩ := am_total w (turn_axis w hi) r
  obtain ⟨b,ws⟩ := hs_total w sign rw am_unit W.2 x
  obtain ⟨c,vj⟩ := hs_total w sign rv (am_null w) V.2 j
  obtain ⟨g,bc⟩ := add b c
  obtain ⟨h,jx⟩ := signed_total w sign j x
  obtain ⟨k,xj⟩ := signed_total w sign x j
  obtain ⟨l,hk⟩ := add h k
  obtain ⟨n,rl,_⟩ := am_total w (ad_axis w rd') l
  obtain ⟨y,ny⟩ := (an_group w).reversible.onto n g
  obtain ⟨t,dt⟩ := divide_vector w rd pd.2 y
  obtain ⟨p,it⟩ := am_total w (turn_axis w hi) t
  exact ⟨m,p,V,W,d,a,r,t,b,c,g,h,k,l,y,n,av,aw,field,base,pd,vs,rd',ir,ws,vj,bc,
    jx,xj,hk,dt,rl,an_swap w ny,it.1⟩

theorem gauge_hamilton_moment (w : rw_marked Q e o f M D P)
    (jet : GaugeHamiltonJet Q e o sign i A x u j m p) :
    GaugeMoment Q e o sign i A (e,x) m := by
  obtain ⟨V,_,d,a,_,_,_,_,_,_,_,_,_,_,av,_,_,base,pd,vs,rd',ir,_⟩ := jet
  obtain ⟨b,ia,_⟩ := am_total w (ad_axis w ir) a
  exact ⟨V,d,a,b,av,base,pd.2,vs,ia,am_compose w ir rd' ia⟩

theorem gauge_hamilton_total (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (base : hs_pair Q e o sign e x e x d) (pd : ro_positive Q e o d)
    (all : hs_defined Q e A) (out : ∀ U V, A U V → Aligned Q e V.1) (j : X) :
    ∃ u m p, GaugeHamiltonJet Q e o sign i A x u j m p := by
  obtain ⟨V,av⟩ := all (e,x) am_unit
  obtain ⟨W,aw⟩ := all (o,j) (am_null w)
  obtain ⟨u,field⟩ := gauge_hamilton_field w (out _ _ av) x
  exact ⟨u,gauge_hamilton_build w hi base pd av aw (out _ _ aw) field⟩

#print axioms GaugeHamiltonField
#print axioms GaugeHamiltonJet
#print axioms gauge_hamilton_field
#print axioms gauge_hamilton_build
#print axioms gauge_hamilton_moment
#print axioms gauge_hamilton_total
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
