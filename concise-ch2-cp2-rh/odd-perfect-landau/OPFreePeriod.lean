import OPGapTransfer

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

/-- A return to one modulo p at an exponent not divisible by r.
    We will take p to be the square of r. -/
def OPFreePeriod (Q : X → X → Prop) (e o r p x : X) : Prop :=
  ∃ k a, (¬ CountDvd Q e o r k) ∧ rpow_at Q e o x k a ∧ CongruentCount Q e o p a e

/-- The complete power of q in x has divisor sum exactly r. -/
def OPExactDonor (Q : X → X → Prop) (e o r x : X) : Prop :=
  ∃ q j y h b, CountPrime Q e o q ∧ CountDvd Q e o q x ∧
    CountMultiplicity Q e o q x j ∧ rpow_at Q e o q j y ∧
    DivisorRead Q e o y h b ∧ SameRow Q b r

theorem op_period_raise (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o)
    (xe : CongruentCount Q e o p x e) (pow : rpow_at Q e o x k a) :
    CongruentCount Q e o p a e := by
  refine rpow_induct pow (fun _ z => CongruentCount Q e o p z e) ?_ ?_
  · exact fun _ _ _ ze => residue_symm (residue_of_row w hp np (count_one w) (am_rev ze))
  exact fun _ _ _ _ _ ih _ mul => residue_mul w hp np xe ih mul am_one_left

theorem op_period_swap (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o)
    (xj : rpow_at Q e o x j y)
    (xk : rpow_at Q e o x k a) (ae : CongruentCount Q e o p a e) :
    ∃ b, rpow_at Q e o y k b ∧ CongruentCount Q e o p b e := by
  have hj := rpow_count xj
  have hk := rpow_count xk
  obtain ⟨z,_,jk⟩ := cd_mul w hj hk
  obtain ⟨b,_,aj,_⟩ := rpow_total w (rpow_axis w xk) hj
  obtain ⟨c,_,yk,_⟩ := rpow_total w (rpow_axis w xj) hk
  have eq := rpow_congr w (op_iterated_power w xk aj (aq_comm w jk (cd_axis w hk)))
    (op_iterated_power w xj yk jk) am_refl am_refl
  exact ⟨b,rpow_move w yk am_refl am_refl (am_rev eq),op_period_raise w hp np ae aj⟩

/-- Use the product of the two exponents. Both readings then
    return together and the product still misses r. -/
theorem op_period_pair (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (hp : rc_count Q e o p) (np : ¬ SameRow Q p o)
    (xy : am_mul Q e o x y z)
    (left : OPFreePeriod Q e o r p x) (right : OPFreePeriod Q e o r p y) :
    OPFreePeriod Q e o r p z := by
  obtain ⟨j,a,rj,xj,ae⟩ := left
  obtain ⟨k,b,rk,yk,be⟩ := right
  have hj := rpow_count xj
  have hk := rpow_count yk
  obtain ⟨t,_,jk⟩ := cd_mul w hj hk
  have rt : ¬ CountDvd Q e o r t := fun hit => (count_euclid w hr hj hk jk hit).elim rj rk
  obtain ⟨c,_,ak,_⟩ := rpow_total w (rpow_axis w xj) hk
  obtain ⟨g,_,bj,_⟩ := rpow_total w (rpow_axis w yk) hj
  obtain ⟨h,cg,_⟩ := am_total w (rpow_axis w ak) g
  have xt := op_iterated_power w xj ak jk
  have yt := op_iterated_power w yk bj (aq_comm w jk (cd_axis w hk))
  exact ⟨t,h,rt,(rpow_product w xy xt yt).mpr cg,residue_mul w hp np
    (op_period_raise w hp np ae ak) (op_period_raise w hp np be bj) cg am_one_left⟩

#print axioms OPFreePeriod
#print axioms OPExactDonor
#print axioms op_period_raise
#print axioms op_period_swap
#print axioms op_period_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
