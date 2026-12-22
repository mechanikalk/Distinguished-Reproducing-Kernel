import OPCapShortCube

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

/-- Beyond the fixed threshold K, the cubic return at i+1
    would put 2^i strictly above the bound for p^i. -/
theorem op_cap_short_index {F G J K L U Z : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (ff : am_mul Q e o F F G) (vv : am_mul Q e o v v a) (da : am_mul Q e o d a b)
    (hK : rc_count Q e o K) (gk : Within Q e o G K) (bk : Within Q e o b K)
    (hp : CountPrime Q e o p) (pu : rpow_at Q e o p i U) (ie : IntrinsicSum Q i e J)
    (hL : rc_count Q e o L) (dj : am_mul Q e o d J x) (lx : Within Q e o L x)
    (vl : am_mul Q e o v L r) (rr : am_mul Q e o r r y) (yy : IntrinsicSum Q y y Z)
    (uz : Within Q e o U Z) : Within Q e o J K := by
  have hd := rc_succ (count_one w) two
  have hl := rc_succ (rc_succ hd three) four
  have hJ := rc_succ (rpow_count pu) ie
  apply (op_bound w hJ hK).resolve_right
  rintro ⟨g,hg,_,kg⟩
  have kj : Within Q e o K J := ⟨g,hg,kg⟩
  have dp := op_twice w (count_one w) hp.2.1 ⟨p,hp.1,am_one_left⟩ hp.2.2.1 two
  obtain ⟨_,u,_,di,low⟩ := op_growth_three_floor w hd hp.1 dp pu
  obtain ⟨m,hm,jj⟩ := cd_mul w hJ hJ
  obtain ⟨n,hn,cube⟩ := cd_mul w hJ hm
  obtain ⟨z,_,lc⟩ := cd_mul w hl hn
  have gap := op_prime_scale_double w two three four five ff ie di jj cube lc (within_trans w gk kj)
  have upper := op_cap_short_cube w two three four vv da hL hJ dj lx
    (within_trans w bk kj) vl rr yy jj cube lc
  exact read_no_back w gap (within_trans w low (within_trans w uz upper))

/-- At k ≤ i+i the full power divides the square at i.
    A common bound for p^i therefore gives one for p^k. -/
theorem op_cap_short_square {A U W Y : X} (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (pa : rpow_at Q e o p k A) (pu : rpow_at Q e o p i U)
    (ii : IntrinsicSum Q i i s) (ks : Within Q e o k s)
    (hW : rc_count Q e o W) (uw : Within Q e o U W) (ww : am_mul Q e o W W Y) :
    Within Q e o A Y := by
  have hu := op_period_power_count w hp.1 pu
  obtain ⟨x,_,uu⟩ := cd_mul w hu hu
  have ps := rpow_add w pu pu ii uu
  have ax := (multiplicity_power_test w hp ((multiplicity_power w hp ps p).1 am_refl) pa).mpr ks
  exact within_trans w (divisor_within w (op_period_power_count w hp.1 pa)
    (op_pow_live w hp.2.1 ps) ax) (op_mul_limits w hW hu uw uw uu ww)

#print axioms op_cap_short_index
#print axioms op_cap_short_square
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
