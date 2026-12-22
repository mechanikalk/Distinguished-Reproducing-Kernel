import OPFortLengthOrder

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

/-- The square divisible by seven forces its fourth power into m.
    Cancelling seven from m = 7b leaves the cube in b, hence 49
    divides the length. In particular the length reaches 25. -/
theorem op_fort_length {F S : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (five : IntrinsicSum Q l e F) (seven : IntrinsicSum Q t l S)
    (hp : CountPrime Q e o p) (odd : ¬ CountDvd Q e o d p)
    (pow : rpow_at Q e o p k a) (first : DivisorRead Q e o a h b)
    (ke : IntrinsicSum Q k e j) (sb : am_mul Q e o S b m) (om : ¬ CountDvd Q e o d m)
    (rm : CountDvd Q e o r m) (sr : CountDvd Q e o S r)
    (hy : rc_count Q e o y) (yy : am_mul Q e o y y r)
    (rest : DivisorRead Q e o r c v) (va : SameRow Q v a)
    (gg : am_mul Q e o F F g) : Within Q e o g j ∧ Within Q e o F p := by
  have hd := rc_succ (count_one w) two
  have hF := rc_succ (rc_succ (rc_succ hd three) four) five
  have hs := op_seven_prime w two three four seven
  have hb := (count_read_counts w first.2).2.2
  have os : ¬ CountDvd Q e o d S := fun ds => om (cd_trans w ds ⟨b,hb,sb⟩)
  have ob : ¬ CountDvd Q e o d b := fun db =>
    om (cd_trans w db ⟨S,hs.1,aq_comm w sb (cd_axis w hb)⟩)
  obtain ⟨u,hu,ss⟩ := cd_mul w hs.1 hs.1
  have sy := (count_euclid w hs hy hy yy sr).elim (fun h => h) (fun h => h)
  have ur := op_pair_dvd w hs.1 hy sy sy ss yy
  have hit := op_unscale w hs.2.1 hs.1 ss sb (cd_trans w ur rm)
  have pt := op_fort_length_base w two three four seven hp odd pow first ke os ob hit
  have fp := (op_odd_prime_gap w two three (az_rotate w four two five) hp odd).2.resolve_left pt
  have div := cd_move w (cd_self w (count_read_counts w rest.2).2.2) am_refl va
  have uy := op_fort_length_root w two three four seven hp pt pow hy yy sr rest div ss
  obtain ⟨n,hn,su⟩ := cd_mul w hs.1 hu
  obtain ⟨x,_,uu⟩ := cd_mul w hu hu
  have xr := op_pair_dvd w hu hy uy uy uu yy
  have nb := op_unscale w hs.2.1 hn (op_reassociate w ss su uu) sb (cd_trans w xr rm)
  have uj := op_fort_length_order w two hp pow first ke hs os sr rest div ss su nb
  have fs : Within Q e o F S := ⟨d,hd,an_swap w (az_rotate w three (an_swap w five) seven)⟩
  exact ⟨within_trans w (op_mul_limits w hs.1 hF fs fs gg ss)
    (divisor_within w hu (roc_live w (rpow_count pow) ke) uj),fp⟩

#print axioms op_fort_length
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
