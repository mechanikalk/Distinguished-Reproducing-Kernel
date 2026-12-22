import OPClassElevenBlock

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

/-- Eleven has the same residue as seven modulo four. -/
theorem op_class_eleven_distinct {S I : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (seven : IntrinsicSum Q t l S)
    (eleven : IntrinsicSum Q S l I) (hs : CountPrime Q e o s)
    (sl : CongruentCount Q e o l s e) : ¬ SameRow Q s I := by
  intro eq
  have ht := rc_succ (rc_succ (count_one w) two) three
  have hl := rc_succ ht four
  have nl := roc_live w ht four
  have hS := op_seven_prime w two three four seven
  have si := residue_add_multiple w hS.1 hl nl (count_one w)
    (am_one_right w (cd_axis w hl)) eleven
  have ie := residue_trans w hl (residue_symm (residue_of_row w hl nl hs.1 eq)) sl
  exact op_fort_back_class w two three four seven hS (residue_trans w hl si ie) am_refl

/-- The factor I occurs in the square remainder. All primes of
    the remainder return at odd lengths, so both I·B and the
    remainder do. The exceptional power inherits this return. -/
theorem op_class_eleven_back {F I : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (tl : am_mul Q e o t l x) (hi : CountPrime Q e o I) (ix : Within Q e o I x)
    (pd : CountPrime Q e o d) (hp : CountPrime Q e o p) (pi : ¬ CountDvd Q e o p I)
    (pow : rpow_at Q e o p k a) (first : DivisorRead Q e o a h b)
    (ia : am_mul Q e o I a n) (ib : am_mul Q e o I b m)
    (base : DivisorRead Q e o r c v) (or' : ¬ CountDvd Q e o d r)
    (ov : ¬ CountDvd Q e o d v) (vn : CountDvd Q e o v n)
    (hs : CountPrime Q e o s) (si : ¬ SameRow Q s I)
    (full : rpow_at Q e o s j y) (yr : am_mul Q e o y r m) :
    OPFreePeriod Q e o d p y := by
  have hb := (count_read_counts w first.2).2.2
  have hy := op_period_power_count w hs.1 full
  have hr := (count_read_counts w base.2).1
  have no := (multiplicity_power w hs full I).2 si
  have ir := (count_euclid w hi hy hr yr ⟨b,hb,ib⟩).resolve_left
    (fun hit => (multiplicity_support w hi no).mp hit am_refl)
  have all : ∀ q, CountPrime Q e o q → CountDvd Q e o q r → OPFreePeriod Q e o d p q := by
    intro q hq qr
    obtain ⟨i,z,m',h',g,j',u,ti,qi,_,_,power,rest,_,gu⟩ := op_split_read w hq base
    have gv : CountDvd Q e o g v := ⟨u,(count_read_counts w rest.2).2.2,gu⟩
    exact op_class_eleven_block w two three four five tl hi ix hp pi pow ia hq
      (fun dq => or' (cd_trans w dq qr)) qi ((multiplicity_support w hq ti).mp qr)
      power (fun dg => ov (cd_trans w dg gv)) (cd_trans w gv vn)
  have de : ¬ CountDvd Q e o d e := by
    rintro ⟨u,hu,du⟩
    exact pd.2.2.1 (factor_one w pd.1 hu du).1
  have whole := op_period_pair w pd hp.1 hp.2.1 ib (all I hi ir)
    ⟨e,b,de,rpow_one w (cd_axis w hb),op_hex_first w hp pow first⟩
  have rest := op_fort_back_rest w pd hp hr base.1 all
  exact op_mixed_free_div w pd hp.1 hp.2.1 hy (aq_comm w yr (cd_axis w hr)) rest whole

#print axioms op_class_eleven_distinct
#print axioms op_class_eleven_back
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
