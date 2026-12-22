import OPGridLevel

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

/-- Each step of the power adds the tally of its base. -/
theorem op_grid_level_power (w : rw_marked Q e o f M D P)
    (tj : CountMultiplicity Q e o p x j) (pow : rpow_at Q e o x i y)
    (ij : am_mul Q e o i j k) : CountMultiplicity Q e o p y k := by
  refine rpow_induct pow (fun i y => ∀ k, am_mul Q e o i j k →
    CountMultiplicity Q e o p y k) ?_ ?_ k ij
  · exact fun _ _ io ye _ mul => tally_start ye ((am_zero w mul).mpr (.inl io))
  intro i l u y prev ih il xu k lk
  obtain ⟨b,_,ib⟩ := cd_mul w (rpow_count prev) (tally_output w (hit_weight w p) tj)
  exact tally_product w tj (ih b ib) xu
    (an_swap w (ad_right w (an_group w) il ib am_one_left lk))

/-- The target contains all the indicated powers of primes in the scan.
    Any divisor supported by those rows can therefore be raised to the
    common exponent. At s = 12 this exponent is 24L. -/
theorem op_grid_level_join {S : X → Prop} {L V W : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hs : rc_count Q e o s) (hL : rc_count Q e o L)
    (dg : am_mul Q e o d L g) (ds : am_mul Q e o d s m) (mi : am_mul Q e o m L i)
    (fac : OPFact Q e o k a) (hV : rc_count Q e o V) (nV : ¬ SameRow Q V o)
    (Va : CountDvd Q e o V a) (hW : rc_count Q e o W) (nW : ¬ SameRow Q W o)
    (support : ∀ p, CountPrime Q e o p → CountDvd Q e o p V →
      S p ∧ Within Q e o h p ∧ Within Q e o p k)
    (each : ∀ p v u n y, CountPrime Q e o p → CountDvd Q e o p a → S p →
      Within Q e o h p → Within Q e o p k → CountMultiplicity Q e o p a v →
      am_mul Q e o s v u → am_mul Q e o g u n → rpow_at Q e o p n y → CountDvd Q e o y W)
    (power : rpow_at Q e o V i x) : CountDvd Q e o x W := by
  have hi := rpow_count power
  have hg := count_mul w (rc_succ (count_one w) two) hL dg
  have gs := aq_quad w ds (am_one_right w (cd_axis w hL)) dg (am_one_right w (cd_axis w hs)) mi
  apply (multiplicity_order w (op_period_power_count w hV power) (op_pow_live w nV power) hW nW).mpr
  intro p r t hp tr tt
  obtain ⟨j,tj⟩ := tally_exists w (hit_weight w p) hV nV
  obtain ⟨b,_,ib⟩ := cd_mul w hi (tally_output w (hit_weight w p) tj)
  have br := tally_unique w (hit_weight w p) (op_grid_level_power w tj power ib) tr
  have ij := am_move w ib am_refl am_refl br
  rcases hs_row_cases w j o with jo|nj
  · have ro := (am_zero w ij).mpr (.inr jo)
    exact ⟨t,tally_output w (hit_weight w p) tt,an_swap w ((rc_add_zero w ro).mpr am_refl)⟩
  have pV := (multiplicity_support w hp tj).mpr nj
  obtain ⟨sp,low,pk⟩ := support p hp pV
  obtain ⟨v,tv⟩ := tally_exists w (hit_weight w p) (op_row_counts w fac).2 (op_band_all w fac).1
  obtain ⟨u,hu,sv⟩ := cd_mul w hs (tally_output w (hit_weight w p) tv)
  obtain ⟨n,hn,gu⟩ := cd_mul w hg hu
  obtain ⟨y,_,py,_⟩ := rpow_total w (cd_axis w hp.1) hn
  have yw := each p v u n y hp (cd_trans w pV Va) sp low pk tv sv gu py
  have rn := op_within_mul w hi (multiplicity_forward w Va p j v hp tj tv) ij (am_compose w gs sv gu)
  exact within_trans w rn ((multiplicity_power_test w hp tt py).mp yw)

#print axioms op_grid_level_power
#print axioms op_grid_level_join
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
