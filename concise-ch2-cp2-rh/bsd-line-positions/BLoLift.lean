import BLoLine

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

variable {α β γ δ η θ ξ σ : X}

theorem blo_lift (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (ar : Box Q e o A r) (br : Box Q e o B r)
    (hp : CountPrime Q e o p) (wide : BCeWide Q e o r p)
    (hs : rc_count Q e o s) (room : BLoRoom Q e o r s) (ws : BCeWide Q e o s p)
    (ab : BCeIn Q e o r a b) (base : BARead Q e o A B p (fun _ _ => False) c σ)
    (face : BSqFace Q e o A B m q v p n G)
    (hit : BLoHit Q e o A B r m q v p n σ G a b x d) (xe : IntrinsicSum Q x e ξ) :
    BZkOn Q e o r (BUPoint Q e o A B) a b x ∧ BVAt Q e o p ξ d := by
  obtain ⟨y,u,t,l,pair,ax,ub,ty,pass,ld⟩ := hit
  obtain ⟨pt,obs⟩ := blo_loss w hr ar br hp wide base face pair pass ld xe
  have size := room.2.2.1 a x b u t ab (blo_pair pair).1 ax ub
  have eq := blo_equal w hp hs ws size (bce_extend w room.1 (blo_pair pair).2)
    ty (bv_equal w hp am_refl)
  exact ⟨⟨y,u,pair,pt,ax,(ag_rows w am_refl am_refl eq).mp ub⟩,obs⟩

/-- The same addition twice, first on the cells and then on the losses. -/
theorem blo_three (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (xe : IntrinsicSum Q x e ξ) (ye : IntrinsicSum Q y e η) (ze : IntrinsicSum Q z e θ)
    (xd : BVAt Q e o p ξ d) (yl : BVAt Q e o p η l) (zk : BVAt Q e o p θ k)
    (dl : IntrinsicSum Q d l u) (uk : IntrinsicSum Q u k t)
    (xy : IntrinsicSum Q x y i) (iz : IntrinsicSum Q i z j)
    (ee : IntrinsicSum Q e e β) (be : IntrinsicSum Q β e γ) (jg : IntrinsicSum Q j γ δ) :
    BVAt Q e o p δ t := by
  obtain ⟨a,ib⟩ := (an_group w).reversible.toProbeSum.total i β
  exact bv_add w hp (bv_add w hp xd yl (bp_grid w xy ee ib xe ye) dl) zk
    (bp_grid w iz be jg ib ze) uk

/-- Recover the sum rule even if two or all three inputs agree. -/
theorem blo_sum (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hs : rc_count Q e o s) (room : BLoRoom Q e o r s) (ws : BCeWide Q e o s p)
    (ab : BCeIn Q e o r a b)
    (left : BZkOn Q e o r (BUPoint Q e o A B) a b x)
    (mid : BZkOn Q e o r (BUPoint Q e o A B) a b y)
    (right : BZkOn Q e o r (BUPoint Q e o A B) a b z)
    (xe : IntrinsicSum Q x e ξ) (ye : IntrinsicSum Q y e η) (ze : IntrinsicSum Q z e θ)
    (xd : BVAt Q e o p ξ d) (yl : BVAt Q e o p η l) (zk : BVAt Q e o p θ k)
    (dl : IntrinsicSum Q d l u) (uk : IntrinsicSum Q u k t) (aa : am_mul Q e o a a α)
    (ee : IntrinsicSum Q e e β) (be : IntrinsicSum Q β e γ) (ag : IntrinsicSum Q α γ δ)
    (obs : BVAt Q e o p δ t) :
    ∃ i j, IntrinsicSum Q x y i ∧ IntrinsicSum Q i z j ∧ am_mul Q e o a a j := by
  obtain ⟨_,_,xx,_⟩ := left
  obtain ⟨_,_,yy,_⟩ := mid
  obtain ⟨_,_,zz,_⟩ := right
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨i,xy⟩ := plus x y
  obtain ⟨j,iz⟩ := plus i z
  obtain ⟨h,jg⟩ := plus j γ
  have ht := blo_three w hp xe ye ze xd yl zk dl uk xy iz ee be jg
  have sizes := room.2.2.2 β γ ee be
  have dh := blo_equal w hp hs ws (sizes.1 a α δ (blo_pair ab).1 aa ag)
    (sizes.2 x y z i j h (blo_pair xx).1 (blo_pair yy).1 (blo_pair zz).1 xy iz jg) obs ht
  have aj := (an_group w).cancel (an_swap w ag) (an_swap w jg) dh
  exact ⟨i,j,xy,iz,am_move w aa am_refl am_refl aj⟩

#print axioms blo_lift
#print axioms blo_three
#print axioms blo_sum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
