import BMvStart
import BMvImprove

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

/-- A new prime may be used at each endpoint, scale and lower bound
    for the quotient. The induction always returns to the same G. -/
theorem bmv_reverse (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hd : rc_count Q e o d) (de : IntrinsicSum Q d e s)
    (gap : BMvGap Q e o A B h d s t)
    (some : BMvSome Q e o A B h i t) : BOThin Q e o G := by
  have plus := (an_group w).reversible.toProbeSum.total
  have hs := rc_succ hd de
  obtain ⟨j,ss⟩ := plus s s
  obtain ⟨l,sd⟩ := plus s d
  have hl := count_add w hs hd sd
  have le := defect_assoc w sd de ss
  have hj := rc_succ hl le
  have nj := roc_live w hl le
  refine (be_after w).mpr ?_
  intro m hm nm
  obtain ⟨k,hk,jm⟩ := cd_mul w hj hm
  have nk := aq_live w jm nj nm
  obtain ⟨r,hr,start⟩ := bmv_start w hA hB mask path hd de gap some hk nk
  have finish : ∀ u, IntrinsicSum Q r j u → BEAfter Q e o G k u → BEAfter Q e o G k j := by
    refine rc_induct hr (fun a => ∀ u, IntrinsicSum Q a j u →
      BEAfter Q e o G k u → BEAfter Q e o G k j) ?_ ?_
    · rintro a ao u aj ⟨b,hb,old⟩
      have uj := am_rev ((rc_add_zero w ao).mp (an_swap w aj))
      exact ⟨b,hb,fun n x hn nn bn obs => be_more w hn
        ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr uj⟩ (old n x hn nn bn obs)⟩
    intro a c ha ih ac u cj old
    obtain ⟨v,aj⟩ := plus a j
    have ve := (rc_add_step w ac (an_swap w aj)).mp (an_swap w cj)
    exact ih v aj (bmv_improve w hA hB mask path hd de gap some ss hl le hk nk
      (count_add w ha hj aj) ⟨a,ha,an_swap w aj⟩ ve old)
  obtain ⟨u,rj⟩ := plus r j
  have nu := fun uo => nj (ro_proper w (roc_nonnegative w hr) (roc_nonnegative w hj)
    ((ag_rows w am_refl am_refl uo).mp rj)).2
  obtain ⟨b,hb,late⟩ := finish u rj (start u (count_add w hr hj rj) nu ⟨j,hj,rj⟩)
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  refine ⟨b,hb,?_⟩
  intro n x hn nn bn obs
  exact be_reduce w hj nj hm (count_one w) hn (bo_signed w (bo_sum_data w data) obs)
    jm (am_one_right w (cd_axis w hj)) (late n x hn nn bn obs)

#print axioms bmv_reverse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
