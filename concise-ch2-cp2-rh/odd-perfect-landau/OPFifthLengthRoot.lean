import OPFifthMinus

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

/-- If both primes have unit class modulo four, the full block in
    m cannot be F². Its reading would have class three, even though
    removing both copies of F makes it divide a power of p. -/
theorem op_fifth_length_root {F : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (hf : CountPrime Q e o F)
    (fe : CongruentCount Q e o l F e) (ff : am_mul Q e o F F g)
    (hp : CountPrime Q e o p) (pl : CongruentCount Q e o l p e)
    (pow : rpow_at Q e o p k a) (base : DivisorRead Q e o m c u)
    (hy : rc_count Q e o y) (yy : am_mul Q e o y y m)
    (ga : am_mul Q e o g a u) (fm : CountDvd Q e o F m) : CountDvd Q e o g y := by
  have hd := rc_succ (count_one w) two
  have nd := roc_live w (count_one w) two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have nl := roc_live w ht four
  have ha := op_period_power_count w hp.1 pow
  obtain ⟨x,hx,fx⟩ := (count_euclid w hf hy hy yy fm).elim (fun h => h) (fun h => h)
  have hit : CountDvd Q e o F x := by
    apply (cd_decide w hf.1 hx).resolve_right
    intro miss
    obtain ⟨v,_,xx⟩ := cd_mul w hx hx
    have sq := rpow_succ (rpow_one w (cd_axis w hf.1)) two ff
    obtain ⟨i,s,scan,sa⟩ := op_nona_length_scan w hf ff ha base ga sq hx miss xx
      (aq_quad w fx fx ff xx yy)
    obtain ⟨n,pn⟩ := op_local_factor w hp pow (count_read_counts w scan.2).2.2 sa
    have se := op_period_raise w hl nl pl pn
    have st := op_power_residue w hf sq scan hl nl fe three
    have et := residue_trans w hl (residue_symm se) st
    exact fixed_small_nonmultiple w hl nl hd nd ⟨d,hd,nd,az_rotate w three two four⟩
      (residue_gap_dvd w hl hd (an_swap w three) et)
  obtain ⟨b,hb,fb⟩ := hit
  exact ⟨b,hb,am_compose w ff fb fx⟩

/-- Restricting the unit class from four to two excludes both
    divisibilities between F and two. -/
theorem op_fifth_length_parity {F : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (hf : CountPrime Q e o F)
    (fe : CongruentCount Q e o l F e) :
    CountPrime Q e o d ∧ (¬ CountDvd Q e o d F) ∧ ¬ CountDvd Q e o F d := by
  have one := count_one w
  have hd := rc_succ one two
  have nd := roc_live w one two
  have pd : CountPrime Q e o d :=
    ⟨hd,nd,fun de => am_one_live w (rc_injective w two
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 de),
      fun _ _ hx hy => factor_two w hx hy two⟩
  have of' : ¬ CountDvd Q e o d F := by
    intro hit
    obtain ⟨i,hi,di⟩ := residue_dvd_transport w hd
      (crt_restrict w hd nd ⟨d,hd,op_four w two three four⟩ fe) hit
    exact pd.2.2.1 (factor_one w hd hi di).1
  have fd := op_distinct_free w pd hf (fun eq => of' (cd_move w (cd_self w hd) am_refl eq))
  exact ⟨pd,of',fd⟩

#print axioms op_fifth_length_root
#print axioms op_fifth_length_parity
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
