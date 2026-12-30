import AbcFirstGcd
import AbcQuietDecide

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- A single gap belongs to every height image selected through h. -/
def AbcFirstCover (Q : X → X → Prop) (e o k h u : X) : Prop :=
  ∀ c, rc_count Q e o c → Within Q e o c h → AbcEarlyHeight Q e o k c → CountDvd Q e o c u

/-- Zero passes the residue test but cannot generate the positive inputs. -/
def AbcFirstPass (Q : X → X → Prop) (e o k h x : X) : Prop :=
  ∃ u, am_mul Q e o x x u ∧ AbcFirstCover Q e o k h u

/-- The positive generator of all passing inputs. -/
def AbcFirstInput (Q : X → X → Prop) (e o k h x : X) : Prop :=
  rc_count Q e o x ∧ (¬ SameRow Q x o) ∧
    ∀ y, rc_count Q e o y → (AbcFirstPass Q e o k h y ↔ CountDvd Q e o x y)

theorem abc_first_read (w : rw_marked Q e o f M D P)
    (xx : am_mul Q e o x x u) :
    AbcFirstPass Q e o k h x ↔ AbcFirstCover Q e o k h u := by
  refine ⟨?_,fun hit => ⟨u,xx,hit⟩⟩
  rintro ⟨v,xv,hit⟩ c hc ch sel
  exact cd_move w (hit c hc ch sel) am_refl (am_congr w xv xx am_refl am_refl)

theorem abc_first_motion (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) :
    AbcFirstPass Q e o k h x ↔
      ∀ i n, Turn Q e o i → AbcColumnMotion Q e i x n →
        ∀ c, rc_count Q e o c → Within Q e o c h → AbcEarlyHeight Q e o k c →
          CongruentCount Q e o c e n := by
  obtain ⟨u,hu,xx⟩ := cd_mul w hx hx
  refine (abc_first_read w xx).trans ⟨?_,?_⟩
  · intro hit i n hi ret c hc ch sel
    have ue := ((abc_column_motion w hi hx xx).2 n).mp ret
    obtain ⟨q,hq,cq⟩ := hit c hc ch sel
    obtain ⟨a,b,_,_,_,_,_,ha,hb,na,_,sum,_⟩ := sel
    exact residue_add_multiple w (count_one w) hc (abc_add_live w ha hb na sum) hq cq
      (an_swap w ue)
  intro all c hc ch sel
  obtain ⟨i,hi⟩ := turn_exists w
  obtain ⟨⟨n,ret⟩,read⟩ := abc_column_motion w hi hx xx
  exact residue_gap_dvd w hc hu (an_swap w ((read n).mp ret)) (all i n hi ret c hc ch sel)

/-- Decide the predicate for the least-input scan from the
    recovered tests of the height and square. -/
theorem abc_first_decide (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (hh : rc_count Q e o h) (hx : rc_count Q e o x) :
    AbcFirstPass Q e o k h x ∨ ¬ AbcFirstPass Q e o k h x := by
  obtain ⟨u,hu,xx⟩ := cd_mul w hx hx
  let T := fun c => AbcEarlyHeight Q e o k c ∧ ¬ CountDvd Q e o c u
  have decide : ∀ c, rc_count Q e o c → T c ∨ ¬ T c := by
    intro c hc
    rcases abc_quiet_decide w hk hc with hit|miss
    · rcases cd_decide w hc hu with cu|no
      · exact .inr (fun bad => bad.2 cu)
      exact .inl ⟨hit,no⟩
    exact .inr (fun bad => miss bad.1)
  have move : ∀ c d, rc_count Q e o c → rc_count Q e o d → SameRow Q c d → T c → T d := by
    intro c d hc hd eq bad
    exact ⟨abc_quiet_move w hc hd eq bad.1,fun du => bad.2 (cd_move w du (am_rev eq) am_refl)⟩
  obtain ⟨j,hj⟩ := (an_group w).reversible.toProbeSum.total h e
  rcases abc_quiet_scan w T decide move (rc_succ hh hj) with ⟨c,hc,cj,bad⟩|good
  · exact .inr (fun hit => bad.2 (((abc_first_read w xx).mp hit) c hc
      (abc_radix_previous w hj cj) bad.1))
  refine .inl ((abc_first_read w xx).mpr ?_)
  intro c hc ch sel
  have cj := abc_smooth_above w hc (rc_succ hh hj) ch ⟨e,count_one w,am_one_live w,hj⟩
  exact (cd_decide w hc hu).resolve_right (fun no => good c hc cj ⟨sel,no⟩)

#print axioms AbcFirstCover
#print axioms AbcFirstPass
#print axioms AbcFirstInput
#print axioms abc_first_read
#print axioms abc_first_motion
#print axioms abc_first_decide
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
