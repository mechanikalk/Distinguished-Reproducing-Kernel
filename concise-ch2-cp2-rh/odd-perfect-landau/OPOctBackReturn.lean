import OPOctBackStart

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

/-- The exceptional prime differs from three. Thus the whole
    nine lies in the square. Its two copies of three return at
    p together with B, forcing an odd return for the exceptional power. -/
theorem op_oct_return {F N : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (tt : am_mul Q e o t t N) (pd : CountPrime Q e o d)
    (hp : CountPrime Q e o p) (pn : ¬ CountDvd Q e o p N)
    (pow : rpow_at Q e o p k a) (first : DivisorRead Q e o a h b)
    (na : am_mul Q e o N a n) (nb : am_mul Q e o N b m)
    (base : DivisorRead Q e o r c v) (or' : ¬ CountDvd Q e o d r)
    (ov : ¬ CountDvd Q e o d v) (vn : CountDvd Q e o v n)
    (hs : CountPrime Q e o s) (sl : CongruentCount Q e o l s e)
    (full : rpow_at Q e o s j y) (yr : am_mul Q e o y r m) :
    OPFreePeriod Q e o d p y ∧ CountDvd Q e o N r := by
  have ht := count_prime_three w two three
  have hb := (count_read_counts w first.2).2.2
  have hy := op_period_power_count w hs.1 full
  have hr := (count_read_counts w base.2).1
  have st := (op_hex_lower w two three four five hs sl).2
  have no := (multiplicity_power w hs full t).2 st
  have nt : ¬ CountDvd Q e o t y := fun hit => (multiplicity_support w ht no).mp hit am_refl
  have sq := rpow_succ (rpow_one w (cd_axis w ht.1)) two tt
  have nr := op_power_cancel w ht sq hy hr nt yr ⟨b,hb,nb⟩
  have tr := cd_trans w (show CountDvd Q e o t N from ⟨t,ht.1,tt⟩) nr
  have all : ∀ q, CountPrime Q e o q → CountDvd Q e o q r → OPFreePeriod Q e o d p q := by
    intro q hq qr
    obtain ⟨i,x,m',h',g,j',z,ti,qi,_,_,power,rest,_,gz⟩ := op_split_read w hq base
    have gv : CountDvd Q e o g v := ⟨z,(count_read_counts w rest.2).2.2,gz⟩
    exact op_oct_block w two three four five tt hp pn pow na hq
      (fun dq => or' (cd_trans w dq qr)) qi ((multiplicity_support w hq ti).mp qr)
      power (fun dg => ov (cd_trans w dg gv)) (cd_trans w gv vn)
  have de : ¬ CountDvd Q e o d e := by
    rintro ⟨u,hu,du⟩
    exact pd.2.2.1 (factor_one w pd.1 hu du).1
  have back := all t ht tr
  have nine := op_period_pair w pd hp.1 hp.2.1 tt back back
  have whole := op_period_pair w pd hp.1 hp.2.1 nb nine
    ⟨e,b,de,rpow_one w (cd_axis w hb),op_hex_first w hp pow first⟩
  have rest := op_fort_back_rest w pd hp hr base.1 all
  exact ⟨op_mixed_free_div w pd hp.1 hp.2.1 hy (aq_comm w yr (cd_axis w hr)) rest whole,nr⟩

#print axioms op_oct_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
