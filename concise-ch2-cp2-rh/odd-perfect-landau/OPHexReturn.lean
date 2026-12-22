import OPHexRest

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f f' a b c d g h i j k l m n p q r s t u v x y z : X}

/-- The power sum at p returns to one at p. -/
theorem op_hex_first (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (pow : rpow_at Q e o p k a)
    (first : DivisorRead Q e o a h b) : CongruentCount Q e o p b e := by
  have unit := (readings_unit w).1
  rcases rc_cases (rpow_count pow) with ko|⟨l,hl,le⟩
  · have ae := rpow_congr w pow (rpow_zero (cd_axis w hp.1)) am_refl ko
    exact residue_of_row w hp.1 hp.2.1 (count_read_counts w first.2).2.2
      (divisor_read_unique w first unit ae).2
  have free : ¬ CountDvd Q e o p e := by
    rintro ⟨u,hu,pu⟩
    exact hp.2.2.1 (factor_one w hp.1 hu pu).1
  obtain ⟨x,_,short,_⟩ := rpow_total w (cd_axis w hp.1) hl
  obtain ⟨hx,nx⟩ := tally_input w ((multiplicity_power w hp short p).1 am_refl)
  obtain ⟨j,v,prev,_,hv,_⟩ := divisor_read_exists w hx nx
  obtain ⟨g,pv,ge⟩ := op_recurrence w hp pow free
    (am_one_right w (cd_axis w (count_read_counts w first.2).1))
    ((rpow_step w short le).mp pow) unit prev first
  exact residue_symm (residue_add_multiple w (count_one w) hp.1 hp.2.1 hv pv (an_swap w ge))

/-- Three lies in the square remainder R. Both three and R
    return at p at odd lengths. The two factorizations of m
    therefore give the same property for the exceptional block. -/
theorem op_hex_return (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (pd : CountPrime Q e o d)
    (hp : CountPrime Q e o p) (pt : ¬ CountDvd Q e o p t)
    (pow : rpow_at Q e o p k a) (first : DivisorRead Q e o a h b)
    (ta : am_mul Q e o t a n) (tb : am_mul Q e o t b m)
    (base : DivisorRead Q e o r c v) (or' : ¬ CountDvd Q e o d r)
    (ov : ¬ CountDvd Q e o d v) (vn : CountDvd Q e o v n)
    (hs : CountPrime Q e o s) (st : ¬ SameRow Q s t)
    (full : rpow_at Q e o s j y) (yr : am_mul Q e o y r m) :
    OPFreePeriod Q e o d p y := by
  have ht := count_prime_three w two three
  have hb := (count_read_counts w first.2).2.2
  have hy := op_period_power_count w hs.1 full
  have hr := (count_read_counts w base.2).1
  have no := (multiplicity_power w hs full t).2 st
  have tr := (count_euclid w ht hy hr yr ⟨b,hb,tb⟩).resolve_left
    (fun hit => (multiplicity_support w ht no).mp hit am_refl)
  obtain ⟨rest,all⟩ := op_hex_rest w two three pd hp pt pow ta base or' ov vn
  have de : ¬ CountDvd Q e o d e := by
    rintro ⟨u,hu,du⟩
    exact pd.2.2.1 (factor_one w pd.1 hu du).1
  have whole := op_period_pair w pd hp.1 hp.2.1 tb (all t ht tr)
    ⟨e,b,de,rpow_one w (cd_axis w hb),op_hex_first w hp pow first⟩
  exact op_mixed_free_div w pd hp.1 hp.2.1 hy (aq_comm w yr (cd_axis w hr)) rest whole

#print axioms op_hex_first
#print axioms op_hex_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
