import RHProductAdjointLaws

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
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R S : (X × X) → (X × X) → Prop} {T : X → X → Prop}


/-- Both orthogonal factors, q, eta and the two shifts are self-adjoint
    on the very same input. The ordered product and R are not. -/
def SelfComparison (Q : X → X → Prop) (e o f i : X) :=
  ∃ p k n m j t l W V B H Y Z S F G J T a b c d x y q r,
    IntrinsicSum Q e i p ∧ IntrinsicSum Q n i k ∧ IntrinsicSum Q e e n ∧
    IntrinsicSum Q n n j ∧ IntrinsicSum Q j e m ∧ IntrinsicSum Q n e t ∧
    IntrinsicSum Q e l o ∧ am_mul Q e o e e W ∧ ¬ SameRow Q W o ∧
    SplitDeletion Q e o n e e W l V B H Y Z ∧ SplitDeletion Q e o m e e W l S F G J T ∧
    IntrinsicSum Q V n o ∧ IntrinsicSum Q S m o ∧
    ¬ SameRow Q Y o ∧ ¬ SameRow Q J o ∧ ¬ SameRow Q Z o ∧ ¬ SameRow Q T o ∧
    am_star Q e o Z Z ∧ am_star Q e o T T ∧
    am_mul Q e o a p l ∧ am_mul Q e o b k l ∧
    (∃ u, am_star Q e o V u ∧ am_mul Q e o c p u) ∧
    (∃ u, am_star Q e o S u ∧ am_mul Q e o d k u) ∧
    hp_coords Q e o f (e,a,b) x ∧ hp_coords Q e o f (e,c,d) y ∧ hs_pair Q e o true e x e y t ∧
    hs_read Q e o true e x e y q r ∧ ProductAdjointReading Q e o (e,x) (e,y) q r ∧
    let R := Oblique Q e o true (e,x) (e,y)
    let U := Chain (Projector Q e o true (e,y)) (Projector Q e o true (e,x))
    (∀ A B, Chain R R A B ↔ R A B) ∧ CarrierTrace Q e o f R e ∧
    ¬ FormAdjoint Q e o true R R ∧ ¬ FormAdjoint Q e o true U U ∧ q ≠ o

theorem self_comparison (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (neg : NegativeExample Q e o f i) : SelfComparison Q e o f i := by
  obtain ⟨p,k,n,m,j,t,l,W,V,B,H,Y,Z,S,F,G,J,T,a,b,c,d,x,y,ei,ni,two,four,five,three,el,ee,nw,
    first,second,vn,sm,_,_,_,_,ny,nj,nz,nt,zz,tt,ap,bk,cp,dk,ax,cy,xy,_,idem,tr,no,_,fail⟩ := neg
  have p2 := ro_rise w (ro_unit w).1 (ro_unit w) two
  have p3 := ro_rise w p2.1 (ro_unit w) three
  have live : ¬ hs_form Q e o true (e,x) (e,y) o := fun h => p3.2 (hs_unique w xy h)
  obtain ⟨q,r,read,tests⟩ := (product_adjoint_laws w pin).2.2 x y live
  refine ⟨p,k,n,m,j,t,l,W,V,B,H,Y,Z,S,F,G,J,T,a,b,c,d,x,y,q,r,ei,ni,two,four,five,three,el,ee,nw,
    first,second,vn,sm,ny,nj,nz,nt,zz,tt,ap,bk,cp,dk,ax,cy,xy,read,tests,idem,tr,no,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,comm,_,zero⟩ := tests
  exact ⟨fun h => fail (comm.mp h),fun eq => fail (comm.mp (zero.mpr eq))⟩

#print axioms SelfComparison
#print axioms self_comparison
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
