import BRmReturn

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

/-- Observe one deletion on a retained prime grid. Both counts
    complement actual jumps of the two consecutive layers. The
    difference of the index sums gives the position t = n+1. -/
def BOrLoss (Q : X → X → Prop) (e o A B h : X) (F G : X → X → Prop)
    (c p a n : X) : Prop :=
  CountPrime Q e o p ∧ ¬ CountDvd Q e o p h ∧ rc_count Q e o n ∧
    CountDivision Q e o p n c a ∧ Smaller Q e o c p ∧
    ∃ t m l s b u x y, IntrinsicSum Q n e t ∧ am_mul Q e o p p m ∧
      BQSeen Q e o (BVLeft Q e o A B p F) m t ∧
      CountRead Q e o (BVLeft Q e o A B p F) m l s ∧
      CountRead Q e o (fun i => BVLeft Q e o A B p F i ∧ ¬ SameRow Q i t) m b u ∧
      IntrinsicSum Q b e l ∧ IntrinsicSum Q u t s ∧
      BGdJump Q e o (BOTotal Q e o G) p x ∧
      BGdJump Q e o (BOTotal Q e o (BODiv Q e o G)) p y ∧
      IntrinsicSum Q l x p ∧ IntrinsicSum Q b y p

/-- Every remaining hit gives both jumps, whether or not the
    chosen cell lifts to a rational point on the curve. -/
theorem bor_loss (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (unit : G e e)
    (hp : CountPrime Q e o p) (col : BSpColumn Q e o A B h i F G p)
    (ne : IntrinsicSum Q n e t) (div : CountDivision Q e o p n c a)
    (cp : Smaller Q e o c p) (left : BVLeft Q e o A B p F t) :
    BOrLoss Q e o A B h F G c p a n := by
  obtain ⟨keep,m,l,s,x,_,_,_,pp,read,px,lx,_⟩ := col
  have hn : rc_count Q e o n := by
    obtain ⟨hc,ha,_,_,pc,da⟩ := div
    exact count_add w (count_mul w hp.1 hc pc) ha da
  obtain ⟨j,_,_,⟨d,hd,jd⟩,_,single⟩ :=
    (bq_grid w hp.1 hp.2.1 pp).2 a c div.2.1 div.1 div.2.2.1 cp
  have jt := single t a c am_refl am_refl ⟨n,ne,div⟩
  have seen : BQSeen Q e o (BVLeft Q e o A B p F) m t :=
    ⟨rc_succ hn ne,roc_live w hn ne,⟨d,hd,(ag_rows w jt am_refl am_refl).mp jd⟩,left⟩
  obtain ⟨b,u,cut,be,ut⟩ := ba_take w read (fun _ _ => bv_left_move w) seen
  obtain ⟨y,xy⟩ := (an_group w).reversible.toProbeSum.total x e
  have py := bo_prime_step w data unit hp px xy
  exact ⟨hp,keep,hn,div,cp,t,m,l,s,b,u,x,y,ne,pp,seen,read,cut,be,ut,
    (bgd_jump w data hp px).mpr am_refl,
    (bgd_jump w (bo_repeat_data w data) hp py).mpr am_refl,
    lx,az_rotate w be (an_swap w xy) lx⟩

#print axioms BOrLoss
#print axioms bor_loss
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
