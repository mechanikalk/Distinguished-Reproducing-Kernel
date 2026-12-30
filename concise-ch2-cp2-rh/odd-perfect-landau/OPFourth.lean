import OPShortFinal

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

/-- Every positive odd perfect count has a prime fourth-power divisor.
    Search for an actual witness before treating the negative case.
    The comparison rows through sixty-one are constructed here. -/
theorem op_fourth (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) :
    ∃ p a, CountPrime Q e o p ∧ rpow_at Q e o p l a ∧ CountDvd Q e o a n := by
  have ht := count_prime_three w two three
  have hl := rc_succ ht.1 four
  apply (op_power_search w (count_read_counts w read.2).1 read.1 hl (roc_live w ht.1 four)).resolve_right
  intro miss
  obtain ⟨q,profile⟩ := op_short_powers w two three four read odd perfect miss
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨r,seven⟩ := plus t l
  have hr := op_seven_prime w two three four seven
  obtain ⟨i,six⟩ := plus t t
  obtain ⟨j,twelve⟩ := plus i i
  obtain ⟨m,thirteen⟩ := plus j e
  obtain ⟨k,ten⟩ := plus r t
  obtain ⟨a,_,sixty⟩ := cd_mul w (count_add w ht.1 ht.1 six) (count_add w hr.1 ht.1 ten)
  obtain ⟨b,step⟩ := plus a e
  obtain ⟨tj,values,last⟩ := op_row_values w two three four seven six twelve thirteen ten sixty step
  obtain ⟨hm,hb,re,me,be,rm,mb⟩ :=
    op_low_values w two three four seven six twelve thirteen ten sixty step tj values
  have tm := op_square_supply w two ht profile.2.2.2.1 four tj thirteen (cd_self w hm.1)
  rcases hs_row_cases w q m with qm|qm
  · obtain ⟨x,_,_,mx,rr,_⟩ := values
    exact op_short_thirteen w two three four seven six twelve thirteen read odd perfect profile
      hr re rm qm mx rr tm
  have mn := op_forced_divisor w two read perfect hm (op_class_exclusions w two three hm me).1 tm
  exact op_short_last w two three four seven six twelve thirteen read odd perfect profile
    hr re hb be rm mb ⟨hm,mn,fun eq => qm (am_rev eq),me⟩ tm values last

#print axioms op_fourth
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
