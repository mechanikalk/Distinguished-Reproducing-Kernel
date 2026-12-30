import OPFiveThirtyRead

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

/-- If three divides the length at five then its length-three
    reading divides the full scan. It has class three modulo
    four, so when p has class one this prime divides v. -/
theorem op_five_thirty_length {F L : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (hp : CountPrime Q e o p) (pl : CongruentCount Q e o l p e)
    (pow : rpow_at Q e o p k a) (base : DivisorRead Q e o m c u)
    (hv : rc_count Q e o v) (va : am_mul Q e o v a u)
    (tally : CountMultiplicity Q e o F m h) (le : IntrinsicSum Q h e L)
    (tl : CountDvd Q e o t L) :
    ∃ q, CountPrime Q e o q ∧ CountDvd Q e o q v ∧ CongruentCount Q e o F q e := by
  have one := count_one w
  have hd := rc_succ one two
  have nd := roc_live w one two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have nl := roc_live w ht four
  have hf := op_five_prime w two three four five
  obtain ⟨g,hg,ff⟩ := cd_mul w hf.1 hf.1
  have sq := rpow_succ (rpow_one w (cd_axis w hf.1)) two ff
  obtain ⟨b,q,scan,_⟩ := divisor_read_exists w hg (aq_live w ff hf.2.1 hf.2.1)
  obtain ⟨hq,qe⟩ := op_five_thirty_read w two three four five ff scan
  obtain ⟨x,full,_⟩ := (multiplicity_greatest w hf tally).1
  obtain ⟨hx,nx⟩ := tally_input w ((multiplicity_power w hf full F).1 am_refl)
  obtain ⟨j,z,read,_⟩ := divisor_read_exists w hx nx
  have qu := op_donor_return w base hf tally full read (op_length_dvd w hf sq scan full read three le tl)
  refine ⟨q,hq,(count_euclid w hq hv (op_period_power_count w hp.1 pow) va qu).resolve_right ?_,qe⟩
  intro qa
  obtain ⟨i,pi⟩ := op_local_factor w hp pow hq.1 qa
  have fe := residue_symm (residue_add_multiple w one hl nl one
    (am_one_right w (cd_axis w hl)) (an_swap w five))
  have et := residue_trans w hl (residue_symm (op_period_raise w hl nl pl pi))
    (op_power_residue w hf sq scan hl nl fe three)
  exact fixed_small_nonmultiple w hl nl hd nd ⟨d,hd,nd,az_rotate w three two four⟩
    (residue_gap_dvd w hl hd (an_swap w three) et)

#print axioms op_five_thirty_length
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
