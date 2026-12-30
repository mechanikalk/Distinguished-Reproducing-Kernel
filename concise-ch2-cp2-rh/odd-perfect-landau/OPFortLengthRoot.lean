import OPFortLengthBase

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

/-- If seven occurs just once in the root, the full square of
    seven contributes three to a reading that divides a power
    of a different prime. Thus the root contains two sevens. -/
theorem op_fort_length_root {S : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (seven : IntrinsicSum Q t l S)
    (hp : CountPrime Q e o p) (pt : ¬ SameRow Q p t)
    (pow : rpow_at Q e o p k a) (hy : rc_count Q e o y)
    (yy : am_mul Q e o y y r) (sr : CountDvd Q e o S r)
    (rest : DivisorRead Q e o r c v) (va : CountDvd Q e o v a)
    (ss : am_mul Q e o S S u) : CountDvd Q e o u y := by
  have hd := rc_succ (count_one w) two
  have ht := count_prime_three w two three
  have hs := op_seven_prime w two three four seven
  obtain ⟨x,hx,sx⟩ := (count_euclid w hs hy hy yy sr).elim (fun h => h) (fun h => h)
  have hit : CountDvd Q e o S x := by
    apply (cd_decide w hs.1 hx).resolve_right
    intro miss
    obtain ⟨z,hz,xx⟩ := cd_mul w hx hx
    have uz := aq_quad w sx sx ss xx yy
    have nz : ¬ SameRow Q z o := fun zo => rest.1 ((am_zero w uz).mpr (.inr zo))
    have free : ¬ CountDvd Q e o S z := fun sz =>
      (count_euclid w hs hx hx xx sz).elim miss miss
    have sq := rpow_succ (rpow_one w (cd_axis w hs.1)) two ss
    obtain ⟨i,b,scan,_,_,_⟩ :=
      divisor_read_exists w (count_mul w hs.1 hs.1 ss) (aq_live w ss hs.2.1 hs.2.1)
    obtain ⟨j,g,other,_,hg,_⟩ := divisor_read_exists w hz nz
    have bg := (op_chain_product w hs sq free uz scan other rest).2
    have ba := cd_trans w (show CountDvd Q e o b v from ⟨g,hg,bg⟩) va
    obtain ⟨n,six⟩ := (an_group w).reversible.toProbeSum.total t t
    have tn := aq_comm w ((ri_double w two).mpr six) (cd_axis w ht.1)
    have se := residue_symm (residue_add_multiple w (count_one w) ht.1 ht.2.1 hd tn
      (an_swap w (bezout_translate w four six seven)))
    have bt := op_power_residue w hs sq scan ht.1 ht.2.1 se three
    have tb := residue_dvd_transport w ht.1 (residue_symm bt) (cd_self w ht.1)
    exact (multiplicity_support w ht ((multiplicity_power w hp pow t).2 pt)).mp
      (cd_trans w tb ba) am_refl
  obtain ⟨b,hb,sb⟩ := hit
  exact ⟨b,hb,am_compose w ss sb sx⟩

#print axioms op_fort_length_root
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
