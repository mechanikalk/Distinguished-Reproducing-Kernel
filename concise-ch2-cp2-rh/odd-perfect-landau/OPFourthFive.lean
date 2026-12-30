import OPFiveSource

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

/-- A prime of the remaining part of the five-term sum must
    divide the original endpoint. None of three, five or the
    prime at the start of the chain can be such a divisor. -/
theorem op_fourth_five (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e q)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (tj : CountMultiplicity Q e o q n j)
    (oj : ¬ CountDvd Q e o d j) :
    CountDvd Q e o t n ∧ CountDvd Q e o q n ∧ Smaller Q e o t q ∧
      ∃ p r, CountPrime Q e o p ∧ CountDvd Q e o p n ∧ Smaller Q e o q p ∧
        CountPrime Q e o r ∧ CountDvd Q e o r n ∧
        (¬ SameRow Q r t) ∧ (¬ SameRow Q r q) ∧ ¬ SameRow Q r p := by
  obtain ⟨tn,qn,tq,p,k,a,h,b,m,hp,pn,qp,tk,_,pow,power,_,pe,km,qm,_⟩ :=
    op_five_source w two three four five read odd perfect tj oj
  have hq := op_five_prime w two three four five
  have hd := rc_succ (count_one w) two
  have hl := rc_succ (rc_succ hd three) four
  obtain ⟨x,_,px,_⟩ := rpow_total w (cd_axis w hp.1) hl
  obtain ⟨hx,nx⟩ := tally_input w ((multiplicity_power w hp px p).1 am_refl)
  obtain ⟨i,u,short,_⟩ := divisor_read_exists w hx nx
  have ub := op_length_dvd w hp px short pow power five km qm
  obtain ⟨v,hv,qv,miss⟩ := op_five_cofactor w two three four five hp hq pe px short
  have nv : ¬ SameRow Q v o := fun vo =>
    miss (cd_zero w hq.1 vo)
  have ve : ¬ SameRow Q v e := fun same => op_not_five w two three four five hp px short
    (am_congr w qv (am_one_right w (cd_axis w hq.1)) am_refl same)
  obtain ⟨r,hr,rv⟩ := count_prime_factor w hv nv ve
  have ru := cd_trans w rv ⟨q,hq.1,aq_comm w qv (cd_axis w hv)⟩
  have rb := cd_trans w ru ub
  have rt : ¬ SameRow Q r t := fun eq =>
    op_missing_three w two three four hp px short (cd_move w ru eq am_refl)
  have rq : ¬ SameRow Q r q := fun eq => miss (cd_move w rv eq am_refl)
  have op' : ¬ CountDvd Q e o d p := fun dp => odd (cd_trans w dp pn)
  have or' : ¬ CountDvd Q e o d r := fun dr =>
    (op_power_parity w two hp op' px short).mp (cd_trans w dr ru)
      ⟨d,hd,op_four w two three four⟩
  have notOne : ¬ CountDvd Q e o p e := by
    rintro ⟨z,hz,pz⟩
    exact hp.2.2.1 (factor_one w hp.1 hz pz).1
  have miss' := (op_chain_product w hp px notOne (am_one_right w (cd_axis w hx))
    short (readings_unit w).1 short).1
  have rp : ¬ SameRow Q r p := fun eq => miss' (cd_move w ru eq am_refl)
  have rn := (op_incoming w two read perfect hr or').mpr
    ⟨p,k,a,h,b,hp,pn,fun pr => rp (am_rev pr),tk,pow,power,rb⟩
  exact ⟨tn,qn,tq,p,r,hp,pn,qp,hr,rn,rt,rq,rp⟩

#print axioms op_fourth_five
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
