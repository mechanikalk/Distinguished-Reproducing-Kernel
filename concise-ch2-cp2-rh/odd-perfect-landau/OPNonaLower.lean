import OPNonaUpper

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

/-- At the common length, nine repetitions put the residual
    square in the return and bound it by the squared length. -/
theorem op_nona_lower {C N L F T G J K : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (five : IntrinsicSum Q l e F) (tt : am_mul Q e o t t N)
    (hp : CountPrime Q e o p) (pl : CongruentCount Q e o l p e)
    (pt : CongruentCount Q e o t p e) (op' : ¬ CountDvd Q e o d p)
    (pow : rpow_at Q e o p k a) (first : DivisorRead Q e o a h b)
    (db : CountDvd Q e o d b) (base : DivisorRead Q e o m c u)
    (om : ¬ CountDvd Q e o d m) (ou : ¬ CountDvd Q e o d u)
    (na : am_mul Q e o N a u) (nb : am_mul Q e o N b z) (mm : IntrinsicSum Q m m z)
    (rest : DivisorRead Q e o C i s) (sa : CountDvd Q e o s a)
    (cm : CountDvd Q e o C m) (hy : rc_count Q e o y) (yy : am_mul Q e o y y C)
    (lc : am_mul Q e o l C L) (pg : am_mul Q e o p L G)
    (gg : am_mul Q e o G G J) (jg : am_mul Q e o J G K) (kh : am_mul Q e o K L T) :
    Smaller Q e o T a := by
  have hd := rc_succ (count_one w) two
  have nd := roc_live w (count_one w) two
  have ht := count_prime_three w two three
  have hl := rc_succ ht.1 four
  have hF := rc_succ hl five
  obtain ⟨E,_,dl⟩ := cd_mul w hd hl
  have ep := op_nona_floor w two three four dl hp pl pt
  obtain ⟨g,_,ff⟩ := cd_mul w hF hF
  obtain ⟨j,ke⟩ := (an_group w).reversible.toProbeSum.total k e
  have hj := rc_succ (rpow_count pow) ke
  have nj := roc_live w (rpow_count pow) ke
  have bj := op_power_residue w hp pow first hd nd (op_odd w two hp.1 op') ke
  obtain ⟨r,hr,dr⟩ := residue_dvd_transport w hd bj db
  have nr : ¬ SameRow Q r o := fun ro => nj ((am_zero w dr).mpr (.inr ro))
  have hN := count_mul w ht.1 ht.1 tt
  obtain ⟨v,_,tn⟩ := cd_mul w ht.1 hN
  obtain ⟨g',hg',sq⟩ := (op_square_read w two base om).mp ou
  have vj := op_nona_length_cube w two three four tt hp pl pow first ke hg' sq om base na nb mm tn
  have rr := (ri_double w two).mp dr
  have big := op_nona_half w two three four five ff tt tn hr nr rr vj
  obtain ⟨M,hM,nj'⟩ := cd_mul w hN hj
  obtain ⟨B,_,MM⟩ := cd_mul w hM hM
  have nM := aq_live w nj' (aq_live w tt ht.2.1 ht.2.1) nj
  obtain ⟨P',x,pr,ex,zx⟩ := op_nona_repeat w ht tt hp pt pow first ke nj' nb
  have oc : ¬ CountDvd Q e o d C := fun dc => om (cd_trans w dc cm)
  have cb := op_stair_square w two hp pow rest sa oc hy yy pr ex
    (cd_trans w (cd_add w cm cm mm) zx) MM
  have hc := count_mul w hy hy yy
  exact op_nona_growth w two three four five ff dl tt hp.1 ep pow ke rr big hc
    (divisor_within w hc (aq_live w MM nM nM) cb) nj' MM lc pg gg jg kh

#print axioms op_nona_lower
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
