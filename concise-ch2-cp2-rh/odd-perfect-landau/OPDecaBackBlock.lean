import OPSpaceWindow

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

/-- The square of three is four steps past five. -/
theorem op_deca_back_nine {F N : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (tt : am_mul Q e o t t N) : IntrinsicSum Q F l N := by
  have hd := rc_succ (count_one w) two
  obtain ⟨g,_,dl⟩ := cd_mul w hd (rc_succ (rc_succ hd three) four)
  exact an_swap w ((rc_add_step w five ((ri_double w two).mp dl)).mpr
    (op_nona_eight w two three four tt dl))

/-- An odd reading at a nontrivial odd prime power forces an
    even exponent. The power is at least nine, so its reading
    cannot fit in five. A reading dividing 5A must therefore
    contain p, giving the base an odd return at p. -/
theorem op_deca_back_block {F : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (hp : CountPrime Q e o p) (pt : ¬ CountDvd Q e o p F)
    (pow : rpow_at Q e o p k a) (ta : am_mul Q e o F a n)
    (hq : CountPrime Q e o q) (oq : ¬ CountDvd Q e o d q)
    (full : rpow_at Q e o q j y) (nj : ¬ SameRow Q j o)
    (scan : DivisorRead Q e o y h b) (ob : ¬ CountDvd Q e o d b)
    (bn : CountDvd Q e o b n) : OPFreePeriod Q e o d p q := by
  have one := count_one w
  have hd := rc_succ one two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  obtain ⟨hy,_,hb⟩ := count_read_counts w scan.2
  have dj := (cd_decide w hd (rpow_count full)).resolve_right
    (fun miss => ob ((op_power_parity w two hq oq full scan).mpr miss))
  have pb : CountDvd Q e o p b := by
    refine (cd_decide w hp.1 hb).resolve_right ?_
    intro miss
    have at' := aq_comm w ta (cd_axis w (op_period_power_count w hp.1 pow))
    have bf := (op_base_hits w hp pow (rc_succ hl five) pt at' hb).mp ⟨bn,miss⟩
    have tq := (op_odd_prime_gap w two three (az_rotate w four two five) hq oq).1
    have tj := (multiplicity_power w hq full q).1 am_refl
    have qy := (multiplicity_support w hq tj).mpr nj
    obtain ⟨u,qq,uy⟩ := (op_even_power w two three four hq qy tj dj).1
    obtain ⟨N,_,tt⟩ := cd_mul w ht ht
    have ny := within_trans w (op_mul_limits w hq.1 ht tq tq tt qq)
      (divisor_within w (count_mul w hq.1 hq.1 qq) scan.1 uy)
    have fN : Within Q e o F N := ⟨l,hl,op_deca_back_nine w two three four five tt⟩
    exact read_no_back w ((op_repeated_scan w hq full scan).1 nj)
      (within_trans w (divisor_within w hb (roc_live w hl five) bf) (within_trans w fN ny))
  obtain ⟨i,je⟩ := (an_group w).reversible.toProbeSum.total j e
  have ni : ¬ CountDvd Q e o d i := by
    intro hit
    obtain ⟨x,hx,dx⟩ := cd_diff w hd one dj hit je
    exact am_one_live w (rc_injective w two
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 (factor_one w hd hx dx).1)
  obtain ⟨z,_,prod⟩ := cd_mul w hq.1 hy
  exact ⟨i,z,ni,rpow_succ full je prod,(op_power_hit w hq hp full scan prod je).1.mpr (.inr pb)⟩

#print axioms op_deca_back_nine
#print axioms op_deca_back_block
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
