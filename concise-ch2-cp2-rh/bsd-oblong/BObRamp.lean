import BObTranspose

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

/-- The scan through r already contains the prefix through r.
    Adding that prefix to the old weights raises each by one,
    while the last observed index remains r. -/
theorem bob_ramp (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o) (rs : IntrinsicSum Q r e s)
    (total : BOTotal Q e o G r y) :
    BOScan Q e o (fun d y => Within Q e o d r ∧ BLongRamp Q e o G s d y) o r y := by
  obtain ⟨a,ha,ar⟩ := (rc_cases hr).resolve_left nr
  have sums := bo_sum_data w data
  obtain ⟨x,prev⟩ := bo_exists w sums (rc_null am_refl) ha
  obtain ⟨u,read⟩ := bo_exists w data (rc_null am_refl) hr
  have scan := blong_raise w data.2.2 rs (blong_ramp w data ha ar prev) read
    (bk_next w sums ha ar prev read total)
  exact bqr_scan w (fun _ _ _ _ dr hit => ⟨dr,hit⟩) scan

/-- For spacing s the first possible contribution beyond s
    occurs at s times its successor. This is one past m, so the
    scan through s has exactly its value through r. -/
theorem bob_shorten (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hs : rc_count Q e o s) (st : IntrinsicSum Q s e t) (st' : am_mul Q e o s t N)
    (hm : rc_count Q e o m) (mM : IntrinsicSum Q m e N)
    (hr : rc_count Q e o r) (rs : IntrinsicSum Q r e s)
    (tail' : BOScan Q e o (BLAt Q e o (BLongAfter Q e o s) G m) o s z) :
    BOScan Q e o (BLAt Q e o (BLongAfter Q e o s) G m) o r z := by
  have out := bl_at_data w (blong_after w hs) data hm
  obtain ⟨u,prev⟩ := bo_exists w out (rc_null am_refl) hr
  obtain ⟨v,hit⟩ := out.1 s hs (roc_live w hr rs)
  have uv := bk_next w out hr rs prev hit tail'
  obtain ⟨a,b,_,sb,ab⟩ := hit
  refine ba_fold_move w prev ((rc_add_zero w ((am_zero w ab).mpr (.inr ?_))).mp uv)
  refine blong_empty_prefix w sb (bo_inside w) ?_
  intro i y _ _ im scan
  refine blong_empty_prefix w scan im ?_
  rintro j x _ _ jm (⟨q,_,sq,qx⟩|⟨_,xo⟩)
  · rcases qx with ⟨_,xo⟩|⟨⟨d,hd,nd,sd⟩,_⟩
    · exact xo
    have tq := bds_harmonic_add w (bo_inside w) (be_pos w hd nd) st sd
    exact (read_no_back w ⟨e,count_one w,am_one_live w,mM⟩
      (within_trans w (be_mono w hs tq st' sq) jm)).elim
  exact xo

#print axioms bob_ramp
#print axioms bob_shorten
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
