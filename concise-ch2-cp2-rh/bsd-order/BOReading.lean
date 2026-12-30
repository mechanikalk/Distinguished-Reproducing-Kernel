import BOThin
import BOPrime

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X}

/-- For a presentation using the prime updates only, no extra
    pair at a positive input can change the coefficient. -/
theorem bo_rule (src : BXCoefficients Q e o c n q)
    (data : BOData Q e o F) (rule : BXRule Q e o c F) :
    BOAgree Q e o (BXProduct Q e o c) F := by
  intro x u v hx nx prod read
  exact data.2.2 x x u v hx nx am_refl ((src.2.1 x u).mp prod F rule) read

/-- At a retained prime the local count plus the new reading
    equals one plus the prime plus the depth. -/
theorem bo_count (w : rw_marked Q e o f M D P) (counts : BYCounts Q e o i n q d c)
    (path : BORepeat Q e o (BXProduct Q e o c) j G)
    (hp : CountPrime Q e o p) (pn : ¬ SameRow Q p n) (pq : ¬ SameRow Q p q)
    (pd : ¬ CountDvd Q e o p d) (total : BQCount Q e o p c N)
    (ep : IntrinsicSum Q e p R) (rj : IntrinsicSum Q R j S) (read : G p v) :
    IntrinsicSum Q N v S := by
  have src := counts.2.1
  obtain ⟨t,prod⟩ := src.2.2.1 p hp.1 hp.2.1
  have base := (bt_at w hp pn pq pd counts total ep t).mp prod
  have add := bo_prime w (bo_input w src) (src.1.1 e e am_refl am_refl) path hp prod read
  exact az_rotate w base add rj

theorem bo_blank (w : rw_marked Q e o f M D P) (src : BXCoefficients Q e o c n q)
    (two : IntrinsicSum Q e e n) : BXProduct Q e o c n o := by
  have hn := rc_succ (count_one w) two
  obtain ⟨u,nu⟩ := src.2.2.1 n hn (roc_live w (count_one w) two)
  have read := src.2.2.2.1 n u nu
  exact (read.2.2.2.2 n o am_refl).mpr (read.2.2.2.1 (.inl (cd_self w hn)))

/-- Totality at every depth, calibration at two, and exact agreement
    with all readings that obey the single-prime rule. -/
def BOReading (Q : X → X → Prop) (e o n q d c : X) : Prop :=
  BOData Q e o (BXProduct Q e o c) ∧
  (∀ s, rc_count Q e o s → ∃ G, BORepeat Q e o (BXProduct Q e o c) s G) ∧
  (∀ s G, BORepeat Q e o (BXProduct Q e o c) s G →
    rc_count Q e o s ∧ BOData Q e o G ∧ BOData Q e o (BOTotal Q e o G) ∧
    (∀ u, IntrinsicSum Q n s u → BOTotal Q e o G n u) ∧
    (∀ p t v, CountPrime Q e o p → BXProduct Q e o c p t → G p v → IntrinsicSum Q t s v) ∧
    ∀ p N R S v, CountPrime Q e o p → ¬ SameRow Q p n → ¬ SameRow Q p q →
      ¬ CountDvd Q e o p d → BQCount Q e o p c N → IntrinsicSum Q e p R →
      IntrinsicSum Q R s S → G p v → IntrinsicSum Q N v S) ∧
  (∀ s G t F H, BORepeat Q e o (BXProduct Q e o c) s G → BOData Q e o F →
    F e e → F n o → BORepeat Q e o F t H →
    (BOAgree Q e o (BOTotal Q e o G) (BOTotal Q e o H) ↔
      SameRow Q s t ∧ BOAgree Q e o (BXProduct Q e o c) F)) ∧
  ∀ F, BOData Q e o F → BXRule Q e o c F → ∀ s t H, SameRow Q s t →
    BORepeat Q e o F t H → (BOFades Q e o (BXProduct Q e o c) s ↔ BOThin Q e o H)

theorem bo_reading (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e n)
    (counts : BYCounts Q e o i n q d c) : BOReading Q e o n q d c := by
  have src := counts.2.1
  have data := bo_input w src
  have one := src.1.1 e e am_refl am_refl
  have blank := bo_blank w src two
  refine ⟨data,fun _ => bo_supply,?_,?_,?_⟩
  · intro s G path
    have level := bo_layer w data path
    exact ⟨level.1,level.2,bo_sum_data w (bo_sum_data w level.2),
      fun _ => bo_second w two one blank path,
      fun _ _ _ => bo_prime w data one path,fun _ _ _ _ _ => bo_count w counts path⟩
  · intro s G t F H left out fe fo right
    exact bo_recover w two data out one blank fe fo left right
  intro F out rule s t H st right
  exact bo_replace w data out (bo_rule src out rule) right st

#print axioms bo_rule
#print axioms bo_count
#print axioms bo_blank
#print axioms BOReading
#print axioms bo_reading
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
