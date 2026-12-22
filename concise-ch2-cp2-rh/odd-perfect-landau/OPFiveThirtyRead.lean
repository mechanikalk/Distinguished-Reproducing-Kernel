import OPFiveSupply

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

/-- The reading of five squared is 1 + 5·6. It also has the
    five-term form at two. Every prime divisor is therefore
    one modulo five and at least six, while 31 is below 6². -/
theorem op_five_thirty_read {F : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (ff : am_mul Q e o F F g) (scan : DivisorRead Q e o g h q) :
    CountPrime Q e o q ∧ CongruentCount Q e o F q e := by
  have hf := op_five_prime w two three four five
  have sq := rpow_succ (rpow_one w (cd_axis w hf.1)) two ff
  obtain ⟨i,z,fi,fz,ze⟩ := op_square_terms w two hf sq scan am_refl
  have hi := rc_succ hf.1 fi
  have ni := roc_live w hf.1 fi
  have hz := count_mul w hf.1 hi fz
  have hq := rc_succ hz ze
  have block : OPFifthBlock Q e o d q :=
    ⟨l,i,F,z,op_four w two three four,an_swap w (az_rotate w five two fi),
      five,aq_comm w fz (cd_axis w hi),ze⟩
  have unit : ∀ r, CountPrime Q e o r → CountDvd Q e o r q → CongruentCount Q e o F r e := by
    intro r hr rq
    apply op_fifth_class w two three four five hr (count_one w) two block rq
    intro rf
    obtain ⟨j,hj,fj⟩ := cd_diff w hf.1 (count_one w) ⟨i,hi,fz⟩ (cd_move w rq rf am_refl) ze
    exact hf.2.2.1 (factor_one w hf.1 hj fj).1
  obtain ⟨u,_,ii⟩ := cd_mul w hi hi
  have zi := ad_right w (an_group w) fi fz am_one_left ii
  have qu : Smaller Q e o q u := ⟨F,hf.1,hf.2.1,bezout_translate w (an_swap w fi) ze zi⟩
  have ne : ¬ SameRow Q q e := fun eq => aq_live w fz hf.2.1 ni
    (rc_injective w ze ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 eq)
  have prime : CountPrime Q e o q := by
    apply op_low_prime w hq (roc_live w hz ze) ne hi ii qu
    intro r hr rq
    obtain ⟨x,hx,xe⟩ := (rc_cases hr.1).resolve_left hr.2.1
    have nx : ¬ SameRow Q x o := fun xo => hr.2.2.1 (am_rev ((rc_add_zero w xo).mp (an_swap w xe)))
    have fx := residue_gap_dvd w hf.1 hx (an_swap w xe) (residue_symm (unit r hr rq))
    have ir := (op_shift w (an_swap w fi) (an_swap w xe)).mpr (divisor_within w hf.1 nx fx)
    exact ⟨ir,ir⟩
  exact ⟨prime,unit q prime (cd_self w hq)⟩

#print axioms op_five_thirty_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
