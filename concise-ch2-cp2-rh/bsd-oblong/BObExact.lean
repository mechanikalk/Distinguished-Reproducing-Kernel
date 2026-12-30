import BObIntegrate
import BObPreserve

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

/-- Drop the common last step of a strict comparison. -/
theorem bob_lower (w : rw_marked Q e o f M D P)
    (ab : IntrinsicSum Q a e b) (ib : Smaller Q e o i b) : Within Q e o i a := by
  obtain ⟨j,hj,nj,ij⟩ := ib
  obtain ⟨k,hk,kj⟩ := (rc_cases hj).resolve_left nj
  obtain ⟨l,ik⟩ := (an_group w).reversible.toProbeSum.total i k
  have la := rc_injective w ((rc_add_step w kj ik).mp ij) ab am_refl
  exact ⟨k,hk,(ag_rows w am_refl am_refl la).mp ik⟩

/-- Equality of the first n signed differences is equivalent to
    equality of exactly the first n coefficient rows. The induction
    uses row equality throughout, with no separation assumption on X. -/
theorem bob_exact (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (out : BOData Q e o H) (hn : rc_count Q e o n) :
    BObMatch Q e o G H n ↔
      ∀ i u v, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i n →
        G i u → H i v → SameRow Q u v := by
  refine ⟨?_,bob_preserve w data out⟩
  intro same
  refine rc_induct hn (fun k => Within Q e o k n →
    ∀ i u v, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i k →
      G i u → H i v → SameRow Q u v) ?_ ?_ (bo_inside w)
  · rintro a ao _ i _ _ hi ni ⟨j,hj,ij⟩
    exact (ni (ro_proper w (roc_nonnegative w hi) (roc_nonnegative w hj)
      ((ag_rows w am_refl am_refl ao).mp ij)).1).elim
  rintro a b ha ih ab bn i u v hi ni ⟨j,hj,ij⟩ iu iv
  have prev := ih (within_trans w ⟨e,count_one w,ab⟩ bn)
  rcases rc_cases hj with jo|⟨l,hl,lj⟩
  · have ib := (rc_add_zero w jo).mp ij
    have plus := (an_group w).reversible.toProbeSum.total
    obtain ⟨r,ir⟩ := plus i e
    obtain ⟨s,rs⟩ := plus r e
    have hr := rc_succ hi ir
    have nr := roc_live w hi ir
    obtain ⟨N,hN,rs'⟩ := cd_mul w hr (rc_succ hr rs)
    obtain ⟨m,hm,mN⟩ := (rc_cases hN).resolve_left (aq_live w rs' nr (roc_live w hr rs))
    have bound := within_trans w (show Within Q e o i b from ⟨j,hj,ij⟩) bn
    refine bob_recover w data out hi ni ir rs rs' hm mN ?_ iu iv
      (bob_prefix w data out hn same hr nr ⟨i,hi,ir,bound⟩)
    rintro k x y hk nk ⟨q,hq,nq,kq⟩
    exact prev k x y hk nk (bob_lower w ab ⟨q,hq,nq,(ag_rows w am_refl am_refl ib).mp kq⟩)
  exact prev i u v hi ni (bob_lower w ab ⟨j,hj,roc_live w hl lj,ij⟩) iu iv

/-- On a fixed normalized equation, any prime endpoint suffices
    to distinguish depths, including a prime suppressed by the mask. -/
theorem bob_depth (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (left : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (right : BORepeat Q e o (BUCoeff Q e o A B h) j H)
    (hp : CountPrime Q e o p) : BObMatch Q e o G H p ↔ SameRow Q i j := by
  have src := (bu_reading w hA hB mask).1
  have data := (bo_layer w src left).2
  have out := (bo_layer w src right).2
  have one : BUCoeff Q e o A B h e e := bu_start am_refl am_refl
  have refl : BOAgree Q e o (BUCoeff Q e o A B h) (BUCoeff Q e o A B h) :=
    fun _ _ _ hu nu => src.2.2 _ _ _ _ hu nu am_refl
  constructor
  · intro same
    obtain ⟨x,px⟩ := data.1 p hp.1 hp.2.1
    obtain ⟨y,py'⟩ := out.1 p hp.1 hp.2.1
    exact (biv_prime w src src one one refl left right hp px py').mp
      ((bob_exact w data out hp.1).mp same p x y hp.1 hp.2.1 (bo_inside w) px py')
  intro ij
  exact bob_preserve w data out
    (fun _ _ _ hi ni _ => (bo_layers w src src left right ij).mpr refl _ _ _ hi ni)

#print axioms bob_lower
#print axioms bob_exact
#print axioms bob_depth
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
