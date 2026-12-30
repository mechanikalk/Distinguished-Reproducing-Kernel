import BPtGap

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
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- Both actual scans lose one hit. The difference of their
    remaining sums of positions is exactly p d. -/
theorem bpt_sums (w : rw_marked Q e o f M D P)
    (gap : BPtGap Q e o A B h F G c p a n d) :
    ∃ t u m s r b j y z l,
      IntrinsicSum Q n e t ∧ IntrinsicSum Q m e u ∧
      am_mul Q e o p p s ∧ am_mul Q e o p p r ∧
      CountRead Q e o (fun i => BVLeft Q e o A B p F i ∧ ¬ SameRow Q i t) s b y ∧
      CountRead Q e o (fun i => BVLeft Q e o A B p F i ∧ ¬ SameRow Q i u) r j z ∧
      SameRow Q b j ∧ am_mul Q e o p d l ∧ IntrinsicSum Q z l y ∧
      IntrinsicSum Q t l u := by
  obtain ⟨_,_,m,t,u,l,_,nt,mu,pd,tl,left,right⟩ := gap
  obtain ⟨_,_,_,_,_,i,s,g,H,b,y,_,_,ni,ps,_,read,cut,bg,yi,_⟩ := left
  obtain ⟨_,_,_,_,_,k,r,f',L,j,z,_,_,mk,pr,_,other,alt,jf,zk,_⟩ := right
  have grp := an_group w
  obtain ⟨gf,HL⟩ := ba_single w
    (show BARead Q e o A B p F g H from ⟨s,ps,read⟩) ⟨r,pr,other⟩
  have bj := grp.cancel (an_swap w bg) (an_swap w jf) gf
  have ik := (ag_rows w (grp.single nt ni) am_refl (grp.single mu mk)).mp tl
  obtain ⟨v,zl⟩ := grp.reversible.toProbeSum.total z l
  have vy := grp.cancel (an_swap w (defect_assoc w zl (an_swap w ik) zk))
    (an_swap w yi) (am_rev HL)
  exact ⟨i,k,m,s,r,b,j,y,z,l,ni,mk,ps,pr,cut,alt,bj,pd,
    (ag_rows w am_refl am_refl vy).mp zl,ik⟩

#print axioms bpt_sums
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
