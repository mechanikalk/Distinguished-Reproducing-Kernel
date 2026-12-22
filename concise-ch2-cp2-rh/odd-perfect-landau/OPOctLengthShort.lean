import OPOctLengthValue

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

/-- A pure reading at nine inherits the odd return of p modulo s.
    Its square returns at the same length, but also gives minus one. -/
theorem op_oct_length_two {F N E L : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (tt : am_mul Q e o t t N) (de : am_mul Q e o d N E)
    (hp : CountPrime Q e o p) (pow : rpow_at Q e o p k a)
    (first : DivisorRead Q e o a h b) (ke : IntrinsicSum Q k e L) (ol : ¬ CountDvd Q e o d L)
    (hs : CountPrime Q e o s) (os : ¬ CountDvd Q e o d s)
    (pick : SameRow Q s F ∨ IntrinsicSum Q s e E) (sb : CountDvd Q e o s b)
    (scan : DivisorRead Q e o N c x) (xa : CountDvd Q e o x a) : False := by
  have hx := (count_read_counts w scan.2).2.2
  obtain ⟨j,pj⟩ := op_local_factor w hp pow hx xa
  obtain ⟨y,_,pa⟩ := cd_mul w hp.1 (count_read_counts w first.2).1
  have ye := (op_power_hit w hp hs pow first pa ke).1.mpr (.inr sb)
  obtain ⟨i,hi,xx⟩ := cd_mul w hx hx
  obtain ⟨z,ie⟩ := (an_group w).reversible.toProbeSum.total i e
  have sz := op_oct_length_value w two three four five tt de pick scan xx ie
  obtain ⟨n,jj⟩ := (an_group w).reversible.toProbeSum.total j j
  obtain ⟨u,_,il,ue⟩ := op_local_iterate w hs.1 hs.2.1 (rpow_succ pow ke pa) ye
    (rpow_add w pj pj jj xx)
  exact ol (op_negate_power w two hs os hi ie sz il ue)

/-- If the reading at 3⁴ divides A, eleven does too. A power
    of a prime in the unit class modulo three cannot equal eleven. -/
theorem op_oct_length_four {N : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (tt : am_mul Q e o t t N)
    (hp : CountPrime Q e o p) (pe : CongruentCount Q e o t p e)
    (pow : rpow_at Q e o p k a) (fourth : rpow_at Q e o t l x)
    (scan : DivisorRead Q e o x i v) (va : CountDvd Q e o v a) : False := by
  have ht := count_prime_three w two three
  have hn := count_mul w ht.1 ht.1 tt
  obtain ⟨r,nd⟩ := (an_group w).reversible.toProbeSum.total N d
  have hr := count_add w hn (rc_succ (count_one w) two) nd
  obtain ⟨b,c,nb,nc,cv⟩ := op_nona_square w two three four tt fourth scan
  have rr := op_nona_eleven w two three four hn nd nb nc cv
  obtain ⟨z,pz⟩ := op_local_factor w hp pow hr (cd_trans w ⟨r,hr,rr⟩ va)
  have re := op_period_raise w ht.1 ht.2.1 pe pz
  obtain ⟨j,ne⟩ := (an_group w).reversible.toProbeSum.total N e
  have tj := residue_gap_dvd w ht.1 (rc_succ hn ne)
    (an_swap w (bezout_translate w two ne nd)) (residue_symm re)
  obtain ⟨u,hu,tu⟩ := cd_diff w ht.1 (count_one w) ⟨t,ht.1,tt⟩ tj ne
  exact ht.2.2.1 (factor_one w ht.1 hu tu).1

#print axioms op_oct_length_two
#print axioms op_oct_length_four
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
