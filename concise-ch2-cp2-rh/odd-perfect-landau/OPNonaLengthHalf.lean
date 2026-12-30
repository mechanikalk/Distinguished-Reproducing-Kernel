import OPNonaFour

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

/-- A unit return of d times a square at a prime p forces
    d to return at half the predecessor of p. -/
theorem op_nona_length_half (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (ii : IntrinsicSum Q i i j) (je : IntrinsicSum Q j e p)
    (hx : rc_count Q e o x) (xx : am_mul Q e o x x r)
    (hd : rc_count Q e o d) (dr : am_mul Q e o d r b)
    (be : CongruentCount Q e o p b e) (di : rpow_at Q e o d i v) :
    CongruentCount Q e o p v e := by
  have px : ¬ CountDvd Q e o p x := by
    intro hit
    have pr := cd_trans w hit ⟨x,hx,xx⟩
    have pb := cd_trans w pr ⟨d,hd,aq_comm w dr (cd_axis w (count_mul w hx hx xx))⟩
    obtain ⟨a,ha,pa⟩ := residue_dvd_transport w hp.1 be pb
    exact hp.2.2.1 (factor_one w hp.1 ha pa).1
  obtain ⟨y,_,xi,_⟩ := rpow_total w (cd_axis w hx) (rpow_count di)
  have hy := op_period_power_count w hx xi
  obtain ⟨z,hz,yy⟩ := cd_mul w hy hy
  have ze := op_prime_return w hp je hx px (rpow_add w xi xi ii yy)
  have ri := (rpow_product w xx xi xi).mpr yy
  have hv := op_period_power_count w hd di
  obtain ⟨u,_,vz⟩ := cd_mul w hv hz
  have ue := op_unit_power w hp be ((rpow_product w dr di ri).mpr vz)
  have uv := residue_mul_right w hp.1 hp.2.1 ze hv (aq_comm w vz (cd_axis w hz)) am_one_left
  exact residue_trans w hp.1 (residue_symm uv) ue

/-- At thirteen the half return of two would make thirteen
    divide seven or nine, the two neighbors of its cube. -/
theorem op_nona_length_miss (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (seven : IntrinsicSum Q t l s)
    (six : IntrinsicSum Q t t i) (twelve : IntrinsicSum Q i i j)
    (hp : CountPrime Q e o p) (thirteen : IntrinsicSum Q j e p)
    (sp : Smaller Q e o s p) (hx : rc_count Q e o x) (xx : am_mul Q e o x x r)
    (dr : am_mul Q e o d r b) (be : CongruentCount Q e o p b e) : False := by
  have hd := rc_succ (count_one w) two
  have ht := count_prime_three w two three
  have hl := rc_succ ht.1 four
  have hs := op_seven_prime w two three four seven
  obtain ⟨a,eight⟩ := (an_group w).reversible.toProbeSum.total l l
  have ha := count_add w hl hl eight
  obtain ⟨v,_,aa⟩ := cd_mul w ha ha
  have sq := rpow_succ (rpow_one w (cd_axis w hd)) two (op_four w two three four)
  have cube := rpow_succ sq three ((ri_double w two).mpr eight)
  have ve := op_nona_length_half w hp twelve thirteen hx xx hd dr be
    (rpow_add w cube cube six aa)
  obtain ⟨n,_,tt⟩ := cd_mul w ht.1 ht.1
  have ae := op_nona_eight w two three four tt ((ri_double w two).mpr eight)
  have se := bezout_translate w four (an_swap w seven) eight
  rcases fixed_unit_factors w hp hs.1 se ae aa ve with ps|pn
  · exact fixed_small_nonmultiple w hp.1 hp.2.1 hs.1 hs.2.1 sp ps
  have pt := (count_euclid w hp ht.1 ht.1 tt pn).elim (fun h => h) (fun h => h)
  exact read_no_back w sp (within_trans w (divisor_within w hp.1 ht.2.1 pt) ⟨l,hl,seven⟩)

#print axioms op_nona_length_half
#print axioms op_nona_length_miss
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
