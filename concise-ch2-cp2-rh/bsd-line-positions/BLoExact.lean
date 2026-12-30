import BLoLift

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
variable {E₀ : X → Prop}

variable {α β γ δ η θ ι ξ σ : X}

theorem blo_take (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (ar : Box Q e o A r) (br : Box Q e o B r)
    (hp : CountPrime Q e o p) (wide : BCeWide Q e o r p)
    (base : BARead Q e o A B p (fun _ _ => False) c σ)
    (face : BSqFace Q e o A B m q v p n G)
    (onLine : BZkOn Q e o r (BUPoint Q e o A B) a b x) (xe : IntrinsicSum Q x e ξ) :
    ∃ d, BLoHit Q e o A B r m q v p n σ G a b x d ∧ BVAt Q e o p ξ d := by
  obtain ⟨y,u,pair,pt,ax,ub⟩ := onLine
  obtain ⟨l,pass⟩ := (face r hr ar br wide e _ (count_one w)
    (bzk_one w pair)).2.1.mpr ((bzk_point w).mpr pt)
  obtain ⟨d,ld⟩ := (an_group w).reversible.onto l σ
  exact ⟨d,⟨y,u,y,l,pair,ax,ub,bv_equal w hp am_refl,pass,ld⟩,
    (blo_loss w hr ar br hp wide base face pair pass ld xe).2⟩

/-- At any positive endpoint, the three proposals recover the exact
    bounded line rule and certify the signed test for all lists. -/
theorem blo_exact (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (ar : Box Q e o A r) (br : Box Q e o B r)
    (mask : BUMask Q e o A B h) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ij : IntrinsicSum Q i e j) (eight : BGbEight Q e m)
    (hp : CountPrime Q e o p) (wide : BCeWide Q e o r p)
    (hf : rc_count Q e o g) (fe : IntrinsicSum Q g e p)
    (fy : rpow_at Q e o g i q) (pv : rpow_at Q e o p j v)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (hs : rc_count Q e o s) (room : BLoRoom Q e o r s) (ws : BCeWide Q e o s p)
    (ab : BCeIn Q e o r a b) :
    BLoLine Q e o A B r m q v p n G a b x y z ↔
    BSqFace Q e o A B m q v p n G ∧
    BZkOn Q e o r (BUPoint Q e o A B) a b x ∧
    BZkOn Q e o r (BUPoint Q e o A B) a b y ∧
    BZkOn Q e o r (BUPoint Q e o A B) a b z ∧
    ∃ u t, IntrinsicSum Q x y u ∧ IntrinsicSum Q u z t ∧ am_mul Q e o a a t := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨ξ,xe⟩ := plus x e
  obtain ⟨η,ye⟩ := plus y e
  obtain ⟨θ,ze⟩ := plus z e
  constructor
  · intro line
    have face := blo_face w hr ar br mask path ij eight hp wide hf fe fy pv hn nn hs room ws ab line
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,base,left,mid,right,dl,uk,aa,ee,be,ag,obs⟩ := line
    obtain ⟨lx,xd⟩ := blo_lift w hr ar br hp wide hs room ws ab base face left xe
    obtain ⟨ly,yl⟩ := blo_lift w hr ar br hp wide hs room ws ab base face mid ye
    obtain ⟨lz,zk⟩ := blo_lift w hr ar br hp wide hs room ws ab base face right ze
    exact ⟨face,lx,ly,lz,blo_sum w hp hs room ws ab lx ly lz xe ye ze xd yl zk dl uk
      aa ee be ag obs⟩
  rintro ⟨face,lx,ly,lz,ι,α,xy,iz,aa⟩
  have nil : BCeList Q e o r o (fun _ _ => False) := fun _ start _ => start o am_refl
  obtain ⟨c,σ,base⟩ := bsq_base w hr ar br hp wide nil
  obtain ⟨d,left,xd⟩ := blo_take w hr ar br hp wide base face lx xe
  obtain ⟨l,mid,yl⟩ := blo_take w hr ar br hp wide base face ly ye
  obtain ⟨k,right,zk⟩ := blo_take w hr ar br hp wide base face lz ze
  obtain ⟨u,dl⟩ := plus d l
  obtain ⟨t,uk⟩ := plus u k
  obtain ⟨β,ee⟩ := plus e e
  obtain ⟨γ,be⟩ := plus β e
  obtain ⟨δ,ag⟩ := plus α γ
  exact ⟨c,σ,d,l,k,u,t,α,β,γ,δ,base,left,mid,right,dl,uk,aa,ee,be,ag,
    blo_three w hp xe ye ze xd yl zk dl uk xy iz ee be ag⟩

#print axioms blo_take
#print axioms blo_exact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
