import OPShiftLower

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


/-- A silent divisor a of (2k)! is coprime to the whole shifted
    product. If that product divides (2k)! · y · g^k, the lower
    bound forces a ≤ y. -/
theorem op_shift_miss {F B : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hg : rc_count Q e o g)
    (ng : ¬ SameRow Q g o) (dg : am_mul Q e o d g F)
    (hb : rc_count Q e o b) (hk : rc_count Q e o k)
    (dk : am_mul Q e o d k m) (prod : OPBatch Q e o F b k u)
    (fact : OPFact Q e o m B) (ha : OPSilent Q e o a) (ab : CountDvd Q e o a B)
    (hy : rc_count Q e o y) (ny : ¬ SameRow Q y o) (ya : Smaller Q e o y a)
    (by' : am_mul Q e o B y t) (pg : rpow_at Q e o g k z)
    (tz : am_mul Q e o t z s) : ¬ CountDvd Q e o u s := by
  have hF := count_mul w (rc_succ (count_one w) two) hg dg
  have hu := (op_batch_live w hF hb prod).2.1
  have hB := (op_row_counts w fact).2
  have nB := (op_band_all w fact).1
  have cop : CountCoprime Q e o a u := by
    intro c hc ca cu
    rcases hs_row_cases w c e with ce|ne
    · exact ce
    obtain ⟨p,hp,pc⟩ := count_prime_factor w hc (op_silent_div w ha hc ca).2.1 ne
    obtain ⟨j,r,x,i,n,band,fj,br,xx,ie,pn⟩ := op_batch_hit w hF hb prod hp (cd_trans w pc cu)
    have hx := count_add w hb (count_mul w hF band.1 fj) br
    exact (ha.2.2 p hp (cd_trans w pc ca) ⟨x,i,n,hx,xx,ie,pn⟩).elim
  have hz := op_period_power_count w hg pg
  obtain ⟨r,hr,zb⟩ := cd_mul w hz hB
  have nr := aq_live w zb (op_pow_live w ng pg) nB
  have ry := am_compose w zb by' (aq_comm w tz (cd_axis w hz))
  have ru := op_shift_lower w two hg dg hb hk prod ((ri_double w two).mp dk) fact pg zb
  obtain ⟨v,hv,au⟩ := cd_mul w ha.1 hu
  obtain ⟨l,_,ra⟩ := cd_mul w hr ha.1
  have lv := op_within_mul w ha.1 ru (aq_comm w ra (cd_axis w ha.1)) au
  intro us
  have bs : CountDvd Q e o B s := cd_trans w (show CountDvd Q e o B t from ⟨y,hy,by'⟩)
    ⟨z,hz,tz⟩
  have vs := crt_product_dvd w ha.1 hu au cop (cd_trans w ab bs) us
  exact read_no_back w (op_growth_three_scale w hr nr ya ry ra)
    (within_trans w lv (divisor_within w hv (aq_live w ry nr ny) vs))

#print axioms op_shift_miss
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
