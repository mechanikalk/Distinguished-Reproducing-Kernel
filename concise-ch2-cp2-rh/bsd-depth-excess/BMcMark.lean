import BMcCancel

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

/-- Use one pick and the same complement count c as in the prime
    comparison. Either c is strictly below p with a large gap, or
    every pair ending at this depth has the loss alternative. -/
def BMcMark (Q : X → X → Prop) (e o A B h j : X) (F H : X → X → Prop) (p : X) : Prop :=
  BSpColumn Q e o A B h j F H p ∧
  ∃ c r x, BARead Q e o A B p F c r ∧ H p x ∧ IntrinsicSum Q c x p ∧
    ((Smaller Q e o c p ∧ ∃ J E N, am_mul Q e o j j J ∧ am_mul Q e o x x E ∧
      IntrinsicSum Q J E N ∧ Within Q e o p N) ∨
    ((∃ d y, (SameRow Q d p ∨ am_mul Q e o p p d) ∧ H d y ∧ Smaller Q e o y o) ∧
     ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G → Smaller Q e o i j →
      ∀ k, rc_count Q e o k → BMcCancel Q e o G k ∨ BMcCancel Q e o H k))

theorem bmc_mark (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (other : BORepeat Q e o (BUCoeff Q e o A B h) j H)
    (jj : am_mul Q e o j j J) (hp : CountPrime Q e o p)
    (late : Smaller Q e o J p)
    (mark : BSpColumn Q e o A B h j F H p) : BMcMark Q e o A B h j F H p := by
  refine ⟨mark,?_⟩
  obtain ⟨keep,u,c,r,x,_,_,_,pp,read,px,cx,_⟩ := mark
  refine ⟨c,r,x,⟨u,pp,read⟩,px,cx,?_⟩
  obtain ⟨hj,data⟩ := bo_layer w (bu_reading w hA hB mask).1 other
  rcases bul_sign w (data.2.1 p x hp.1 hp.2.1 px) with hx|neg
  · obtain ⟨E,hE,xx⟩ := cd_mul w hx hx
    obtain ⟨N,add⟩ := (an_group w).reversible.toProbeSum.total J E
    rcases bds_bound w (.inl hp.1) (count_add w (count_mul w hj hj jj) hE add) with small|high
    · rcases bng_square w hA hB mask other hp keep pp jj hx xx add small px (bo_inside w) with
        neg|⟨y,uy,neg⟩
      · exact .inr ⟨⟨p,x,.inl am_refl,px,neg⟩,fun _ _ path ij _ =>
          bmc_cancel w hA hB mask nh path other ij hp.1 hp.2.1 px neg⟩
      exact .inr ⟨⟨u,y,.inr pp,uy,neg⟩,fun _ _ path ij _ => bmc_cancel w hA hB mask nh
        path other ij (count_mul w hp.1 hp.1 pp) (aq_live w pp hp.2.1 hp.2.1) uy neg⟩
    refine .inl ⟨⟨x,hx,?_,cx⟩,J,E,N,jj,xx,add,high⟩
    intro xo
    have eq := (rc_add_zero w ((am_zero w xx).mpr (.inl xo))).mp add
    exact read_no_back w late (within_trans w high
      ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev eq)⟩)
  exact .inr ⟨⟨p,x,.inl am_refl,px,neg⟩,fun _ _ path ij _ =>
    bmc_cancel w hA hB mask nh path other ij hp.1 hp.2.1 px neg⟩

/-- The original independence test supplies a single pick
    before the prime, earlier depth and cancellation scale are tested. -/
theorem bmc_pick (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (other : BORepeat Q e o (BUCoeff Q e o A B h) j H)
    (free : BUIndependent Q e o A B j) :
    ∃ C F, BVPick Q e o A B j C F ∧ BVOutside Q e o (BMcMark Q e o A B h j F H) := by
  obtain ⟨C,chain⟩ := free
  obtain ⟨F,pick⟩ := bv_pick chain
  have marks := bsp_marked w hA hB mask nh other (bv_forget w pick).2.1
  have hj := (bo_layer w (bu_reading w hA hB mask).1 other).1
  obtain ⟨J,hJ,jj⟩ := cd_mul w hj hj
  exact ⟨C,F,pick,bv_map (bv_join w marks (bce_after w hJ))
    (fun _ hp pair => bmc_mark w hA hB mask nh other jj hp pair.2 pair.1)⟩

#print axioms BMcMark
#print axioms bmc_mark
#print axioms bmc_pick
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
