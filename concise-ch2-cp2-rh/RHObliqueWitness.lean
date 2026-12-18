import RHObliqueExample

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

/-- Evaluate the same two roots on the same recovered frame and with
    both reference coefficients equal to one. All deletions stay live. -/
def NegativeExample (Q : X → X → Prop) (e o f i : X) :=
  ∃ p k n m j t l W V B H Y Z S F G J T a b c d x y,
    IntrinsicSum Q e i p ∧ IntrinsicSum Q n i k ∧ IntrinsicSum Q e e n ∧
    IntrinsicSum Q n n j ∧ IntrinsicSum Q j e m ∧ IntrinsicSum Q n e t ∧
    IntrinsicSum Q e l o ∧ am_mul Q e o e e W ∧ ¬ SameRow Q W o ∧
    SplitDeletion Q e o n e e W l V B H Y Z ∧ SplitDeletion Q e o m e e W l S F G J T ∧
    IntrinsicSum Q V n o ∧ IntrinsicSum Q S m o ∧
    ¬ SameRow Q B o ∧ ¬ SameRow Q H o ∧ ¬ SameRow Q F o ∧ ¬ SameRow Q G o ∧
    ¬ SameRow Q Y o ∧ ¬ SameRow Q J o ∧ ¬ SameRow Q Z o ∧ ¬ SameRow Q T o ∧
    am_star Q e o Z Z ∧ am_star Q e o T T ∧
    am_mul Q e o a p l ∧ am_mul Q e o b k l ∧
    (∃ u, am_star Q e o V u ∧ am_mul Q e o c p u) ∧
    (∃ u, am_star Q e o S u ∧ am_mul Q e o d k u) ∧
    hp_coords Q e o f (e,a,b) x ∧ hp_coords Q e o f (e,c,d) y ∧ hs_pair Q e o true e x e y t ∧
    let R := Oblique Q e o true (e,x) (e,y)
    hs_defined Q e R ∧ (∀ U V, Chain R R U V ↔ R U V) ∧ CarrierTrace Q e o f R e ∧
    ¬ FormAdjoint Q e o true R R ∧ ¬ Contractive Q e o R ∧
    ¬ ProjectorsCommute Q e o true (e,x) (e,y)

theorem negative_example (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (recov : ReciprocalLaws Q e o f i K L) :
    NegativeExample Q e o f i := by
  obtain ⟨_,p,k,n,m,j,t,ei,two,ni,four,five,three,hp,hk,pn,km,all⟩ := recov
  have g := an_group w
  have zero := g.reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨l,el,_⟩ := g.inverse e
  have rl := az_diff_axis w am_unit (am_null w) el
  have nl : ¬ SameRow Q l o := fun h => am_one_live w ((rc_add_zero w h).mp el)
  have p2 := ro_rise w (ro_unit w).1 (ro_unit w) two
  have p4 := ro_rise w p2.1 p2 four
  have p5 := ro_rise w p4.1 (ro_unit w) five
  have ne := fun h => am_one_live w (g.cancel two (zero e).2 h)
  have me := fun h => p4.2 (g.cancel (an_swap w five) (zero e).2 h)
  obtain ⟨W,V,B,H,Y,Z,S,F,G,J,T,a,b,c,d,x,y,ee,nw,first,second,ap,bk,cp,dk,ax,cy,
    xy,live,_,_,crit,_⟩ := all e e l l am_unit (am_one_live w) am_unit (am_one_live w) rl nl rl nl
  obtain ⟨vn,nb,nh,ny,nz,zz,no⟩ := negative_split w pin el p2 ne first
  obtain ⟨sm,nf,ng,nj,nt,tt,_⟩ := negative_split w pin el p5 me second
  obtain ⟨⟨_,_,_,defined,_,idem,tr,_⟩,adj,bound⟩ := oblique_unit_iff w pin live
  have fail := fun h => no (crit.mp h).1
  exact ⟨p,k,n,m,j,t,l,W,V,B,H,Y,Z,S,F,G,J,T,a,b,c,d,x,y,ei,ni,two,four,five,three,el,ee,nw,
    first,second,vn,sm,nb,nh,nf,ng,ny,nj,nz,nt,zz,tt,ap,bk,cp,dk,ax,cy,xy,defined,idem,
    (tr e).mpr rfl,fun h => fail (adj.mp h),fun h => fail (bound.mp h),fail⟩

def PositiveExample (Q : X → X → Prop) (e o f i : X) :=
  ∃ p k n m j t W V B H Y Z S F G J T a b c d x y,
    IntrinsicSum Q e i p ∧ IntrinsicSum Q n i k ∧ IntrinsicSum Q e e n ∧
    IntrinsicSum Q n n j ∧ IntrinsicSum Q j e m ∧ IntrinsicSum Q n e t ∧
    am_mul Q e o e e W ∧ SplitDeletion Q e o n e e W p V B H Y Z ∧
    SplitDeletion Q e o m e e W k S F G J T ∧ am_star Q e o p V ∧ am_star Q e o k S ∧
    am_mul Q e o a p p ∧ am_mul Q e o b k k ∧
    (∃ l, am_star Q e o V l ∧ am_mul Q e o c p l) ∧
    (∃ l, am_star Q e o S l ∧ am_mul Q e o d k l) ∧
    hp_coords Q e o f (e,a,b) x ∧ hp_coords Q e o f (e,c,d) y ∧ hs_pair Q e o true e x e y t ∧
    let R := Oblique Q e o true (e,x) (e,y)
    hs_defined Q e R ∧ (∀ U V, Chain R R U V ↔ R U V) ∧ CarrierTrace Q e o f R e ∧
    FormAdjoint Q e o true R R ∧ Contractive Q e o R ∧
    ProjectorsCommute Q e o true (e,x) (e,y)

/-- Choosing the recovered primes themselves gives adjoint partner roots
    and an actual self-adjoint idempotent. -/
theorem positive_example (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (recov : ReciprocalLaws Q e o f i K L) :
    PositiveExample Q e o f i := by
  obtain ⟨_,p,k,n,m,j,t,ei,two,ni,four,five,three,hp,hk,pn,km,all⟩ := recov
  obtain ⟨_,pp,pu⟩ := pn
  obtain ⟨_,kk,ku⟩ := km
  obtain ⟨W,V,B,H,Y,Z,S,F,G,J,T,a,b,c,d,x,y,ee,_,first,second,ap,bk,cp,dk,ax,cy,xy,live,_,_,crit,_⟩ :=
    all e e p k am_unit (am_one_live w) am_unit (am_one_live w)
      (am_star_axis w pp) hp.2.1 (am_star_axis w kk) hk.2.1
  have pv := am_star_move w pp am_refl ((am_cancel w hp.2.1 pu first.2.1.1).mpr am_refl)
  have ks := am_star_move w kk am_refl ((am_cancel w hk.2.1 ku second.2.1.1).mpr am_refl)
  obtain ⟨⟨_,_,_,defined,_,idem,tr,_⟩,adj,bound⟩ := oblique_unit_iff w pin live
  have ok := crit.mpr ⟨pv,ks⟩
  exact ⟨p,k,n,m,j,t,W,V,B,H,Y,Z,S,F,G,J,T,a,b,c,d,x,y,ei,ni,two,four,five,three,ee,first,second,
    pv,ks,ap,bk,cp,dk,ax,cy,xy,defined,idem,(tr e).mpr rfl,adj.mpr ok,bound.mpr ok,ok⟩

#print axioms NegativeExample
#print axioms negative_example
#print axioms PositiveExample
#print axioms positive_example
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
