import OPManyCross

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

/-- If seven divides the square m with reading 7p^k, then
    its root contains two sevens. Otherwise the full power
    7² contributes three, which misses p in the unit class at four. -/
theorem op_sept_length_root (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (seven : IntrinsicSum Q t l s)
    (hp : CountPrime Q e o p) (pl : CongruentCount Q e o l p e)
    (pow : rpow_at Q e o p k a) (base : DivisorRead Q e o m c u)
    (sa : am_mul Q e o s a u) (hy : rc_count Q e o y) (yy : am_mul Q e o y y m)
    (sm : CountDvd Q e o s m) (ss : am_mul Q e o s s r) : CountDvd Q e o r y := by
  have one := count_one w
  have hd := rc_succ one two
  have nd := roc_live w one two
  have ht := count_prime_three w two three
  have hs := op_seven_prime w two three four seven
  have pt : ¬ SameRow Q p t := by
    intro eq
    have hl := rc_succ ht.1 four
    have nl := roc_live w ht.1 four
    have et := residue_trans w hl (residue_symm pl) (residue_of_row w hl nl hp.1 eq)
    exact fixed_small_nonmultiple w hl nl hd nd ⟨d,hd,nd,az_rotate w three two four⟩
      (residue_gap_dvd w hl hd (an_swap w three) et)
  obtain ⟨x,hx,sx⟩ := (count_euclid w hs hy hy yy sm).elim (fun h => h) (fun h => h)
  have hit : CountDvd Q e o s x := by
    apply (cd_decide w hs.1 hx).resolve_right
    intro miss
    obtain ⟨v,hv,xx⟩ := cd_mul w hx hx
    have rv := aq_quad w sx sx ss xx yy
    have nv : ¬ SameRow Q v o := fun vo => base.1 ((am_zero w rv).mpr (.inr vo))
    have free : ¬ CountDvd Q e o s v := fun sv =>
      (count_euclid w hs hx hx xx sv).elim miss miss
    have sq := rpow_succ (rpow_one w (cd_axis w hs.1)) two ss
    obtain ⟨i,b,scan,_,hb,_⟩ :=
      divisor_read_exists w (count_mul w hs.1 hs.1 ss) (aq_live w ss hs.2.1 hs.2.1)
    obtain ⟨j,g,rest,_,hg,_⟩ := divisor_read_exists w hv nv
    obtain ⟨sb,bg⟩ := op_chain_product w hs sq free rv scan rest base
    have ba := op_peel w hs (op_period_power_count w hp.1 pow) sa hb sb ⟨g,hg,bg⟩
    obtain ⟨n,six⟩ := (an_group w).reversible.toProbeSum.total t t
    have tn := aq_comm w ((ri_double w two).mpr six) (cd_axis w ht.1)
    have se := residue_symm (residue_add_multiple w one ht.1 ht.2.1 hd tn
      (an_swap w (bezout_translate w four six seven)))
    have bt := op_power_residue w hs sq scan ht.1 ht.2.1 se three
    have tb := residue_dvd_transport w ht.1 (residue_symm bt) (cd_self w ht.1)
    exact (multiplicity_support w ht ((multiplicity_power w hp pow t).2 pt)).mp
      (cd_trans w tb ba) am_refl
  obtain ⟨b,hb,sb⟩ := hit
  exact ⟨b,hb,am_compose w ss sb sx⟩

#print axioms op_sept_length_root
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
