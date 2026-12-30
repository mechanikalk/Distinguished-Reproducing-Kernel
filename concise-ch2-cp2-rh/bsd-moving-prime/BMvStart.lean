import BMvChange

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

/-- Obtain the first global bound by descent. Only the finite
    initial part contributes an unknown radius. -/
theorem bmv_start (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hd : rc_count Q e o d) (de : IntrinsicSum Q d e s)
    (gap : BMvGap Q e o A B h d s t)
    (some : BMvSome Q e o A B h i t)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) :
    ∃ r, rc_count Q e o r ∧ ∀ m, rc_count Q e o m → ¬ SameRow Q m o →
      Within Q e o r m → BEAfter Q e o G k m := by
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have ho : rc_count Q e o o := rc_null am_refl
  obtain ⟨j,hj,sk⟩ := cd_mul w (rc_succ hd de) hk
  obtain ⟨q,hq,late⟩ := some j hj (aq_live w sk (roc_live w hd de) nk) o ho
  obtain ⟨r,hr,early⟩ := be_prefix w data hk hq
  refine ⟨r,hr,?_⟩
  intro m hm nm rm
  refine ⟨o,ho,?_⟩
  intro n x hn _ _ orig
  refine row_count_descent w (fun a => ∀ u, BOTotal Q e o G a u →
    BEBox Q e o k m a u) ?_ hn x orig
  intro a ha ih u read
  rcases hs_row_cases w a o with ao|na
  · exact be_blank w hk hm ao read
  obtain ⟨c,hc,ac|qc⟩ := rc_distance w ha hq
  · exact be_more w ha rm (early a u ha na ⟨c,hc,ac⟩ read)
  exact bmv_hold w hA hB mask path hd de gap hk hm nm sk ha na
    (fun b y hb lt => ih b hb lt y) (late a ha na ⟨c,hc,qc⟩) read

#print axioms bmv_start
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
