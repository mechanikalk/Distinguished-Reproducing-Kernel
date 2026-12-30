import OPNonaLengthOrder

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

/-- For 2m = 9B and σ(m) = 9A, the square m contains 3⁶.
    Removing the nine leaves four copies in B. -/
theorem op_nona_length_six {N : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (tt : am_mul Q e o t t N) (hp : CountPrime Q e o p) (pl : CongruentCount Q e o l p e)
    (pow : rpow_at Q e o p k a) (first : DivisorRead Q e o a h b)
    (hy : rc_count Q e o y) (yy : am_mul Q e o y y m) (base : DivisorRead Q e o m c u)
    (na : am_mul Q e o N a u) (nb : am_mul Q e o N b z) (mm : IntrinsicSum Q m m z)
    (tn : am_mul Q e o t N v) (vv : am_mul Q e o v v s) (nn : am_mul Q e o N N r) :
    CountDvd Q e o t m ∧ CountDvd Q e o s m ∧ CountDvd Q e o r b := by
  have one := count_one w
  have hd := rc_succ one two
  have ht := count_prime_three w two three
  have hN := count_mul w ht.1 ht.1 tt
  have hb := (count_read_counts w first.2).2.2
  obtain ⟨i,hi,tb⟩ := cd_mul w ht.1 hb
  have td := fixed_small_nonmultiple w ht.1 ht.2.1 hd (roc_live w one two)
    ⟨e,one,am_one_live w,three⟩
  have tm := (count_euclid w ht hd (count_mul w hy hy yy) ((ri_double w two).mpr mm)
    ⟨i,hi,op_reassociate w tt tb nb⟩).resolve_left td
  have vy := op_nona_length_root w two three four tt hp pl pow first hy yy tm base na nb mm tn
  have sm := op_pair_dvd w (count_mul w ht.1 hN tn) hy vy vy vv yy
  have nr := aq_quad w tn tn tt nn vv
  exact ⟨tm,sm,op_unscale w (aq_live w tt ht.2.1 ht.2.1) (count_mul w hN hN nn) nr nb
    (cd_add w sm sm mm)⟩

/-- Three copies reach the length k+1. -/
theorem op_nona_length_cube {N : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (tt : am_mul Q e o t t N) (hp : CountPrime Q e o p) (pl : CongruentCount Q e o l p e)
    (pow : rpow_at Q e o p k a) (first : DivisorRead Q e o a h b) (ke : IntrinsicSum Q k e j)
    (hy : rc_count Q e o y) (yy : am_mul Q e o y y m) (om : ¬ CountDvd Q e o d m)
    (base : DivisorRead Q e o m c u) (na : am_mul Q e o N a u)
    (nb : am_mul Q e o N b z) (mm : IntrinsicSum Q m m z)
    (tn : am_mul Q e o t N v) : CountDvd Q e o v j := by
  have ht := count_prime_three w two three
  have hN := count_mul w ht.1 ht.1 tt
  have hv := count_mul w ht.1 hN tn
  obtain ⟨s,_,vv⟩ := cd_mul w hv hv
  obtain ⟨r,_,nn⟩ := cd_mul w hN hN
  obtain ⟨tm,_,rb⟩ := op_nona_length_six w two three four tt hp pl pow first hy yy base na nb mm tn vv nn
  exact op_nona_length_order w two three tt hp pow first ke (fun dt => om (cd_trans w dt tm))
    tm base na tn (op_reassociate w tt tn nn) rb

#print axioms op_nona_length_six
#print axioms op_nona_length_cube
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
