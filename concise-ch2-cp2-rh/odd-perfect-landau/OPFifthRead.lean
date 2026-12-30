import OPFifthShare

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


/-- Compare the readings of the same prime at lengths R and 5R.
    The new factor is the grouped reading at a=p^R. -/
theorem op_fifth_read {F H R L : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (hp : CountPrime Q e o p) (short : rpow_at Q e o p j y)
    (part : DivisorRead Q e o y i v) (je : IntrinsicSum Q j e R) (py : am_mul Q e o p y a)
    (long : rpow_at Q e o p k x) (full : DivisorRead Q e o x h b)
    (ke : IntrinsicSum Q k e L) (rf : am_mul Q e o R F L)
    (block : OPFifthBlock Q e o a H) (hH : rc_count Q e o H) :
    am_mul Q e o v H b := by
  obtain ⟨r,hr,re⟩ := (rc_cases hp.1).resolve_left hp.2.1
  have nr : ¬ SameRow Q r o := fun ro => hp.2.2.1 (am_rev ((rc_add_zero w ro).mp (an_swap w re)))
  obtain ⟨g,hg,rv⟩ := cd_mul w hr (count_read_counts w part.2).2.2
  have ge := op_geometric w hp short part re py rv
  have hf := op_five_prime w two three four five
  obtain ⟨z,_,az,_⟩ := rpow_total w (cd_axis w (rc_succ hg ge)) hf.1
  have pz := (rpow_step w long ke).mp (op_iterated_power w (rpow_succ short je py) az rf)
  obtain ⟨u,_,gh⟩ := cd_mul w hg hH
  have ue := op_fifth_turn w two three four five hg ge block gh az
  obtain ⟨s,_,rb⟩ := cd_mul w hr (count_read_counts w full.2).2.2
  have us := rc_injective w ue (op_geometric w hp long full re pz rb) am_refl
  obtain ⟨n,_,vh⟩ := cd_mul w (count_read_counts w part.2).2.2 hH
  exact am_move w vh am_refl am_refl ((am_cancel w nr (op_reassociate w rv vh gh) rb).mpr us)

/-- The grouped reading is one modulo two for an odd base. -/
theorem op_fifth_odd {F H : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (ae : CongruentCount Q e o d a e) (block : OPFifthBlock Q e o a H) :
    ¬ CountDvd Q e o d H := by
  have hd := rc_succ (count_one w) two
  have nd := roc_live w (count_one w) two
  have pd : CountPrime Q e o d := ⟨hd,nd,fun de => am_one_live w (rc_injective w two
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 de),
    fun _ _ ha hb ab => factor_two w ha hb two ab⟩
  have hf := op_five_prime w two three four five
  have fd := fixed_small_nonmultiple w hf.1 hf.2.1 hd nd
    ⟨t,rc_succ hd three,roc_live w hd three,an_swap w (az_rotate w four two five)⟩
  exact fun hit => fd (cd_move w (cd_self w hd) (op_fifth_unit w two three four five pd block hit ae) am_refl)

#print axioms op_fifth_read
#print axioms op_fifth_odd
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
