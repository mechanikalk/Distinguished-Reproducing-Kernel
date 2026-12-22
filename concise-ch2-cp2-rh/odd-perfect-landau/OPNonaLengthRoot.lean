import OPNonaLengthTwo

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

/-- At a factorization y = q^j x with q missing x,
    the reading of q^(2j) in y² already divides A. -/
theorem op_nona_length_scan (w : rw_marked Q e o f M D P)
    (hq : CountPrime Q e o q) (qq : am_mul Q e o q q n)
    (ha : rc_count Q e o a) (base : DivisorRead Q e o m c u)
    (na : am_mul Q e o n a u) (full : rpow_at Q e o q i z)
    (hx : rc_count Q e o x) (miss : ¬ CountDvd Q e o q x)
    (xx : am_mul Q e o x x r) (zr : am_mul Q e o z r m) :
    ∃ j v, DivisorRead Q e o z j v ∧ CountDvd Q e o v a := by
  obtain ⟨hz,nz⟩ := tally_input w ((multiplicity_power w hq full q).1 am_refl)
  have nr : ¬ SameRow Q r o := fun ro => base.1 ((am_zero w zr).mpr (.inr ro))
  obtain ⟨j,v,scan,_,hv,_⟩ := divisor_read_exists w hz nz
  obtain ⟨l,g,rest,_,hg,_⟩ := divisor_read_exists w (count_mul w hx hx xx) nr
  have free : ¬ CountDvd Q e o q r := fun qr => (count_euclid w hq hx hx xx qr).elim miss miss
  obtain ⟨qv,vg⟩ := op_chain_product w hq full free zr scan rest base
  exact ⟨j,v,scan,op_nona_length_peel w hq qq ha na hv qv ⟨g,hg,vg⟩⟩

/-- The first three in the root forces a second and a third.
    The alternatives would leave the full powers 3² or 3⁴. -/
theorem op_nona_length_root {N : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (tt : am_mul Q e o t t N) (hp : CountPrime Q e o p) (pl : CongruentCount Q e o l p e)
    (pow : rpow_at Q e o p k a) (first : DivisorRead Q e o a h b)
    (hy : rc_count Q e o y) (yy : am_mul Q e o y y m) (tm : CountDvd Q e o t m)
    (base : DivisorRead Q e o m c u) (na : am_mul Q e o N a u)
    (nb : am_mul Q e o N b z) (mm : IntrinsicSum Q m m z)
    (tn : am_mul Q e o t N v) : CountDvd Q e o v y := by
  have ht := count_prime_three w two three
  have hN := count_mul w ht.1 ht.1 tt
  have ha := (count_read_counts w first.2).1
  have sq := rpow_succ (rpow_one w (cd_axis w ht.1)) two tt
  obtain ⟨x,hx,tx⟩ := (count_euclid w ht hy hy yy tm).elim (fun h => h) (fun h => h)
  obtain ⟨r,hr,xx⟩ := cd_mul w hx hx
  have nr := aq_quad w tx tx tt xx yy
  have hit : CountDvd Q e o t x := by
    apply (cd_decide w ht.1 hx).resolve_right
    intro miss
    obtain ⟨i,g,scan,ga⟩ := op_nona_length_scan w ht tt ha base na sq hx miss xx nr
    obtain ⟨q,rr⟩ := (an_group w).reversible.toProbeSum.total r r
    obtain ⟨p',_,nq⟩ := cd_mul w hN (count_add w hr hr rr)
    have eq := (an_group w).single (ag_distrib w rr nr nr nq) mm
    have qb := (am_cancel w (aq_live w tt ht.2.1 ht.2.1) nq nb).mpr eq
    exact op_nona_length_two w two three four hp pow first sq scan ga hx xx
      (am_move w ((ri_double w two).mpr rr) am_refl am_refl qb)
  obtain ⟨s,hs,ts⟩ := hit
  have ns := am_compose w tt ts tx
  obtain ⟨q,hq,tq⟩ := (cd_decide w ht.1 hs).resolve_right (by
    intro miss
    obtain ⟨g,_,nn⟩ := cd_mul w hN hN
    obtain ⟨j,_,ss⟩ := cd_mul w hs hs
    have fourth := rpow_add w sq sq (az_rotate w three two four) nn
    obtain ⟨i,v',scan,va⟩ := op_nona_length_scan w ht tt ha base na fourth hs miss ss
      (aq_quad w ns ns nn ss yy)
    exact op_nona_four w two three four tt hp pl pow fourth scan va)
  exact ⟨q,hq,am_compose w (aq_comm w tn (cd_axis w hN)) tq ns⟩

#print axioms op_nona_length_scan
#print axioms op_nona_length_root
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
