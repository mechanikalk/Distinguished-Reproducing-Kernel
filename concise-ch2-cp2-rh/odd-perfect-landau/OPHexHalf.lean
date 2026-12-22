import OPHexReturn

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

/-- If an odd power of s returns to one in odd length,
    every power of s avoids minus one. -/
theorem op_hex_miss (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (pd : CountPrime Q e o d)
    (hp : CountPrime Q e o p) (odd : ¬ CountDvd Q e o d p)
    (hs : rc_count Q e o s) (full : rpow_at Q e o s j y) (oj : ¬ CountDvd Q e o d j)
    (back : OPFreePeriod Q e o d p y)
    (half : rpow_at Q e o s l z) (ze : IntrinsicSum Q z e g) : ¬ CountDvd Q e o p g := by
  intro pg
  obtain ⟨k,a,ok,yk,ae⟩ := back
  obtain ⟨n,_,jk⟩ := cd_mul w (rpow_count full) (rpow_count yk)
  have sn := op_iterated_power w full yk jk
  obtain ⟨v,zn,ve⟩ := op_period_swap w hp.1 hp.2.1 half sn ae
  have dn := op_negate_power w two hp odd (op_period_power_count w hs half) ze pg zn ve
  exact (count_euclid w pd (rpow_count full) (rpow_count yk) jk dn).elim oj ok

/-- For j = 2i+1 the reading contains s^(i+1)+1.
    This factor misses p, so it must divide six. -/
theorem op_hex_half {S : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (pd : CountPrime Q e o d)
    (hp : CountPrime Q e o p) (odd : ¬ CountDvd Q e o d p)
    (pow : rpow_at Q e o p k a) (hS : rc_count Q e o S) (ps : ¬ CountDvd Q e o p S)
    (sa : am_mul Q e o S a u) (hs : CountPrime Q e o s) (oj : ¬ CountDvd Q e o d j)
    (full : rpow_at Q e o s j y) (power : DivisorRead Q e o y h b) (bu : CountDvd Q e o b u)
    (back : OPFreePeriod Q e o d p y)
    (short : rpow_at Q e o s i x) (il : IntrinsicSum Q i e l) (ij : IntrinsicSum Q i l j)
    (sx : am_mul Q e o s x z) (ze : IntrinsicSum Q z e g) : CountDvd Q e o g S := by
  obtain ⟨hx,nx⟩ := tally_input w ((multiplicity_power w hs short s).1 am_refl)
  obtain ⟨c,v,scan,_,hv,_⟩ := divisor_read_exists w hx nx
  have vg := op_double_special_product w hs short scan full power il ij sx ze
  have hg := rc_succ (count_mul w hs.1 hx sx) ze
  have gu := cd_trans w (show CountDvd Q e o g b from ⟨v,hv,aq_comm w vg (cd_axis w hg)⟩) bu
  have miss := op_hex_miss w two pd hp odd hs.1 full oj back (rpow_succ short il sx) ze
  exact (op_base_hits w hp pow hS ps (aq_comm w sa (cd_axis w (op_period_power_count w hp.1 pow)))
    hg).mp ⟨gu,miss⟩

#print axioms op_hex_miss
#print axioms op_hex_half
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
