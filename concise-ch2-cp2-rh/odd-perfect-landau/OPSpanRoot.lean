import OPSpanLength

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

/-- The short length is itself a return modulo S. Consequently
    the entire square reading of S divides p^J. -/
theorem op_span_root {S J L : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hS : CountPrime Q e o S) (sd : ¬ CountDvd Q e o S d)
    (hp : CountPrime Q e o p) (ss : am_mul Q e o S S r)
    (scan : DivisorRead Q e o r i b) (ph : rpow_at Q e o p h b)
    (pow : rpow_at Q e o p k a) (first : DivisorRead Q e o a c u)
    (ke : IntrinsicSum Q k e L) (jj : IntrinsicSum Q J J L)
    (nJ : ¬ SameRow Q J o) (px : rpow_at Q e o p J x)
    (su : CountDvd Q e o S u) (xe : IntrinsicSum Q x e z)
    (hv : rc_count Q e o v) (vz : am_mul Q e o v z u) :
    CountDvd Q e o S v ∧ Within Q e o r x := by
  obtain ⟨q,_,pa⟩ := cd_mul w hp.1 (op_period_power_count w hp.1 pow)
  have ret := (op_power_hit w hp hS pow first pa ke).1.mpr (.inr su)
  have hj := op_span_half w two (rpow_count ph) (rpow_count px) (op_span_odd w two hS hp ss scan ph)
    (op_span_order w two hS hp ss scan ph (rpow_succ pow ke pa) ret) jj
  have bx := (multiplicity_power_test w hp ((multiplicity_power w hp px p).1 am_refl) ph).mpr
    (divisor_within w (rpow_count ph) nJ hj)
  have rb := op_sum_bound w scan
  have hx := op_period_power_count w hp.1 px
  have sq := rpow_succ (rpow_one w (cd_axis w hS.1)) two ss
  obtain ⟨g,y,sg,sy,ye⟩ := op_square_terms w two hS sq scan am_refl
  have be := residue_symm (residue_add_multiple w (count_one w) hS.1 hS.2.1
    (rc_succ hS.1 sg) sy (an_swap w ye))
  have back := op_multiple_return w hp.1 hS.1 hS.2.1 ph px hj be
  have zd := residue_add_right w hS.1 hS.2.1 back (count_one w) xe two
  exact ⟨(count_euclid w hS hv (rc_succ hx xe) vz su).resolve_right
    (fun sz => sd (residue_dvd_transport w hS.1 zd sz)),within_trans w rb
      (divisor_within w (count_read_counts w scan.2).2.2 (op_pow_live w hp.2.1 px) bx)⟩

#print axioms op_span_root
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
