import AbcColumnUnit
import AbcColumnNine
import AbcColumnTurn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d h i j k n p r t u v x y z : X}

/-- The return itself cannot serve as the incident count. Nine
    is selected from index five on, and even three misses the
    return for every input. The unit reading uses its gap instead. -/
theorem abc_column_miss (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (nine : am_mul Q e o t t c) (pick : AbcEarlyHeight Q e o j c)
    (hk : rc_count Q e o k) (jk : Within Q e o j k)
    (hi : Turn Q e o i) (hx : rc_count Q e o x) (ret : AbcColumnMotion Q e i x n) :
    (¬ CountDvd Q e o t n) ∧
      ∀ v, Q n v → ¬ AbcCommonColumn Q e o (AbcEarlyHeight Q e o k) v := by
  obtain ⟨a,ha,xx⟩ := cd_mul w hx hx
  have ae := ((abc_column_motion w hi hx xx).2 n).mp ret
  have miss : ¬ CountDvd Q e o t n :=
    fun tn => abc_column_turn w two three ⟨x,a,n,hx,xx,ae,tn⟩
  refine ⟨miss,?_⟩
  intro v nv col
  have ht := rc_succ (rc_succ (count_one w) two) three
  have nt := roc_live w (rc_succ (count_one w) two) three
  have cn := (abc_common_column_read w (rc_succ ha ae) nv).mp col c
    (count_mul w ht ht nine) (aq_live w nine nt nt) (abc_quiet_lower w hk jk pick)
  exact miss (cd_trans w (show CountDvd Q e o t c from ⟨t,ht,nine⟩) cn)

/-- The same motion as in the quarter-turn test. Existence, the
    bounded family, the obstruction to using the full return and
    the exact universal identification are separate conclusions. -/
def AbcColumnLaws (Q : X → X → Prop) (e o : X) : Prop :=
  (∃ i, Turn Q e o i) ∧
  (∀ i x, Turn Q e o i → rc_count Q e o x →
    ∃ a, am_mul Q e o x x a ∧ (∃ n, AbcColumnMotion Q e i x n) ∧
      ∀ p, AbcColumnMotion Q e i x p ↔ IntrinsicSum Q a e p) ∧
  (∀ T : X → Prop, (∃ v, AbcCommonColumn Q e o T v) ↔ AbcColumnUnit Q e o T) ∧
  (∀ (T : X → Prop) h, rc_count Q e o h →
    AbcColumnUnit Q e o (fun c => T c ∧ Within Q e o c h)) ∧
  (∃ d t h j c, IntrinsicSum Q e e d ∧ IntrinsicSum Q d e t ∧ am_mul Q e o d d h ∧
    IntrinsicSum Q h e j ∧ am_mul Q e o t t c ∧ AbcEarlyHeight Q e o j c ∧
    ∀ k i x n, rc_count Q e o k → Within Q e o j k →
      Turn Q e o i → rc_count Q e o x → AbcColumnMotion Q e i x n →
        (¬ CountDvd Q e o t n) ∧
        ∀ v, Q n v → ¬ AbcCommonColumn Q e o (AbcEarlyHeight Q e o k) v) ∧
  (AbcUniform Q e o ↔ ∀ k, rc_count Q e o k → (¬ SameRow Q k o) →
    AbcColumnUnit Q e o (AbcEarlyHeight Q e o k))

theorem abc_column_laws (w : rw_marked Q e o f M D P) : AbcColumnLaws Q e o := by
  refine ⟨turn_exists w,?_,abc_column_unit w,?_,?_,abc_column_identify w⟩
  · intro i x hi hx
    obtain ⟨a,_,xx⟩ := cd_mul w hx hx
    exact ⟨a,xx,abc_column_motion w hi hx xx⟩
  · intro T h hh
    exact (abc_column_unit w _).mp (abc_common_column_prefix w T hh)
  obtain ⟨d,t,h,j,c,two,three,four,five,nine,pick⟩ := abc_column_seed w
  exact ⟨d,t,h,j,c,two,three,four,five,nine,pick,
    fun _ _ _ _ => abc_column_miss w two three nine pick⟩

#print axioms abc_column_miss
#print axioms AbcColumnLaws
#print axioms abc_column_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
