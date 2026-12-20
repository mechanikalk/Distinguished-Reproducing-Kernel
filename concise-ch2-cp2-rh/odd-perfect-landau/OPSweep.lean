import OPPowerCancel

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

/-- Cancel the common factor of a hit and the endpoint. -/
theorem op_unscale (w : rw_marked Q e o f M D P) (np : ¬ SameRow Q p o)
    (hx : rc_count Q e o x) (px : am_mul Q e o p x y)
    (pm : am_mul Q e o p m n) (yn : CountDvd Q e o y n) : CountDvd Q e o x m := by
  obtain ⟨k,hk,yk⟩ := yn
  obtain ⟨u,_,xk⟩ := cd_mul w hx hk
  obtain ⟨v,pu,_⟩ := am_total w (ad_axis w px) u
  have um := (am_cancel w np pu pm).mpr (am_rev (am_assoc w px xk yk pu))
  exact ⟨k,hk,am_move w xk am_refl am_refl um⟩

/-- If p does not divide x, removing one p from the endpoint preserves
    the divisibility test. This uses the recovered prime product test. -/
theorem op_peel (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hm : rc_count Q e o m) (pm : am_mul Q e o p m n)
    (hx : rc_count Q e o x) (miss : ¬ CountDvd Q e o p x)
    (xn : CountDvd Q e o x n) : CountDvd Q e o x m := by
  obtain ⟨k,hk,xk⟩ := xn
  obtain ⟨u,hu,pu⟩ := (count_euclid w hp hx hk xk ⟨m,hm,pm⟩).resolve_left miss
  obtain ⟨y,_,px⟩ := cd_mul w hp.1 hx
  have yu := am_compose w (aq_comm w px (cd_axis w hx)) pu xk
  exact op_unscale w hp.2.1 hx px pm ⟨u,hu,yu⟩

/-- In n = p^k*m, with p absent from m, the hits not divisible by p
    are exactly the divisors of m. Both tests use the original scan. -/
theorem op_base_hits (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k d) (hm : rc_count Q e o m) (miss : ¬ CountDvd Q e o p m)
    (dm : am_mul Q e o d m n) (hx : rc_count Q e o x) :
    (CountDvd Q e o x n ∧ ¬ CountDvd Q e o p x) ↔ CountDvd Q e o x m := by
  refine ⟨?_,fun xm => ⟨cd_trans w xm ⟨d,(tally_input w ((multiplicity_power w hp pow p).1 am_refl)).1,
    aq_comm w dm (cd_axis w hm)⟩,fun px => miss (cd_trans w px xm)⟩⟩
  rintro ⟨xn,free⟩
  refine rpow_induct pow (fun _ a => ∀ b, am_mul Q e o a m b → CountDvd Q e o x b →
    CountDvd Q e o x m) ?_ ?_ n dm xn
  · intro _ a _ ae b am xb
    exact cd_move w xb am_refl (am_congr w am am_one_left ae am_refl)
  intro j _ a b old ih _ pa z bm xz
  obtain ⟨y,hy,ay⟩ := cd_mul w ((tally_input w ((multiplicity_power w hp old p).1 am_refl)).1) hm
  obtain ⟨u,pu,_⟩ := am_total w (cd_axis w hp.1) y
  have py := am_move w pu am_refl am_refl (am_rev (am_assoc w pa ay bm pu))
  exact ih y ay (op_peel w hp hy py hx free xz)

/-- The part of the scan on multiples of p has sum p times the
    sum at m. Each hit in either direction has a matching visit. -/
theorem op_multiples (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (pm : am_mul Q e o p m n) (nn : ¬ SameRow Q n o)
    (base : DivisorRead Q e o m j u)
    (hits : CountRead Q e o (fun x => CountDvd Q e o x n ∧ CountDvd Q e o p x) n c s) :
    am_mul Q e o p u s := by
  obtain ⟨r,_,pu⟩ := cd_mul w hp.1 (count_read_counts w base.2).2.2
  have rs : Within Q e o r s := by
    refine op_scaled w hp.1 hp.2.1 ?_ base.2 hits pu
    rintro x y hx ⟨k,hk,xk⟩ px
    have yn : CountDvd Q e o y n := ⟨k,hk,am_compose w px xk pm⟩
    exact ⟨⟨yn,x,hx,px⟩,divisor_within w (count_mul w hp.1 hx px) nn yn⟩
  have sr : Within Q e o s r := by
    refine op_reverse w hp.1 hp.2.1 ?_ hits base.2 pu
    rintro y _ ⟨yn,x,hx,px⟩
    have xm := op_unscale w hp.2.1 hx px pm yn
    exact ⟨x,hx,px,divisor_within w hx base.1 xm,fun _ eq => cd_move w xm eq am_refl⟩
  exact am_move w pu am_refl am_refl (count_bound_antisymm w rs sr)

/-- The remaining sum is read directly at the bottom of the chains. -/
theorem op_bottom (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k d) (free : ¬ CountDvd Q e o p m)
    (dm : am_mul Q e o d m n) (nn : ¬ SameRow Q n o) (base : DivisorRead Q e o m j u)
    (hits : CountRead Q e o (fun x => CountDvd Q e o x n ∧ ¬ CountDvd Q e o p x) n c s) :
    SameRow Q s u := by
  have hm := (count_read_counts w base.2).1
  apply count_bound_antisymm w
  · refine op_scaled w (count_one w) (am_one_live w) ?_ hits base.2 am_one_left
    intro x y hx hit xy
    have xm := (op_base_hits w hp pow hm free dm hx).mp hit
    have eq := am_congr w am_one_left xy am_refl am_refl
    have ym := cd_move w xm eq am_refl
    exact ⟨ym,divisor_within w (count_move w hx eq) base.1 ym⟩
  refine op_scaled w (count_one w) (am_one_live w) ?_ base.2 hits am_one_left
  intro x y hx xm xy
  have eq := am_congr w am_one_left xy am_refl am_refl
  have hy := count_move w hx eq
  have hit := (op_base_hits w hp pow hm free dm hy).mpr (cd_move w xm eq am_refl)
  exact ⟨hit,divisor_within w hy nn hit.1⟩

#print axioms op_unscale
#print axioms op_peel
#print axioms op_base_hits
#print axioms op_multiples
#print axioms op_bottom
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
