import BLoFree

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

/-- The surviving count plus one recovers the original affine count.
    The position sum is advanced by the removed cell, not by one. -/
def BLoDrop (Q : X → X → Prop) (e o A B r p c σ a b x d : X) : Prop :=
  ∃ y u k t, BCeIn Q e o r x y ∧ am_mul Q e o a x u ∧ IntrinsicSum Q u b y ∧
    BARead Q e o A B p (BVInsert Q (fun _ _ => False) x y) k t ∧
    IntrinsicSum Q k e c ∧ IntrinsicSum Q t d σ ∧ BVCell Q e o p x y d

/-- All three deletions start from the same original pair of totals. -/
def BLoBalance (Q : X → X → Prop) (e o A B r p a b x y z : X) : Prop :=
  ∀ c σ, BARead Q e o A B p (fun _ _ => False) c σ →
    ∃ d l k u t α β γ δ,
      BLoDrop Q e o A B r p c σ a b x d ∧ BLoDrop Q e o A B r p c σ a b y l ∧
      BLoDrop Q e o A B r p c σ a b z k ∧
      IntrinsicSum Q d l u ∧ IntrinsicSum Q u k t ∧ am_mul Q e o a a α ∧
      IntrinsicSum Q e e β ∧ IntrinsicSum Q β e γ ∧ IntrinsicSum Q α γ δ ∧ BVAt Q e o p δ t

theorem blo_drop (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (ar : Box Q e o A r) (br : Box Q e o B r)
    (hp : CountPrime Q e o p) (wide : BCeWide Q e o r p)
    (base : BARead Q e o A B p (fun _ _ => False) c σ)
    (onLine : BZkOn Q e o r (BUPoint Q e o A B) a b x) (xe : IntrinsicSum Q x e ξ) :
    ∃ d, BLoDrop Q e o A B r p c σ a b x d ∧ BVAt Q e o p ξ d := by
  obtain ⟨y,u,pair,pt,ax,ub⟩ := onLine
  have nil : BCeList Q e o r o (fun _ _ => False) := fun _ start _ => start o am_refl
  have fresh : BCuFresh Q (fun _ _ => False) x y := fun _ _ bad => bad.elim
  obtain ⟨k,t,d,read,cell,ke,td⟩ := bsq_delete w hr ar br hp wide nil pair pt fresh base
  exact ⟨d,⟨y,u,k,t,pair,ax,ub,read,ke,td,cell⟩,blo_cell w hp cell xe⟩

/-- No growth information is used to obtain the position balance. -/
theorem blo_balance (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (ar : Box Q e o A r) (br : Box Q e o B r)
    (hp : CountPrime Q e o p) (wide : BCeWide Q e o r p)
    (triple : BZkOn Q e o r (BUPoint Q e o A B) a b x ∧
    BZkOn Q e o r (BUPoint Q e o A B) a b y ∧
    BZkOn Q e o r (BUPoint Q e o A B) a b z ∧
    ∃ u t, IntrinsicSum Q x y u ∧ IntrinsicSum Q u z t ∧ am_mul Q e o a a t) :
    BLoBalance Q e o A B r p a b x y z := by
  intro c σ base
  obtain ⟨lx,ly,lz,ι,α,xy,iz,aa⟩ := triple
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨ξ,xe⟩ := plus x e
  obtain ⟨η,ye⟩ := plus y e
  obtain ⟨θ,ze⟩ := plus z e
  obtain ⟨d,left,xd⟩ := blo_drop w hr ar br hp wide base lx xe
  obtain ⟨l,mid,yl⟩ := blo_drop w hr ar br hp wide base ly ye
  obtain ⟨k,right,zk⟩ := blo_drop w hr ar br hp wide base lz ze
  obtain ⟨u,dl⟩ := plus d l
  obtain ⟨t,uk⟩ := plus u k
  obtain ⟨β,ee⟩ := plus e e
  obtain ⟨γ,be⟩ := plus β e
  obtain ⟨δ,ag⟩ := plus α γ
  exact ⟨d,l,k,u,t,α,β,γ,δ,left,mid,right,dl,uk,aa,ee,be,ag,
    blo_three w hp xe ye ze xd yl zk dl uk xy iz ee be ag⟩

#print axioms BLoDrop
#print axioms BLoBalance
#print axioms blo_drop
#print axioms blo_balance
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
