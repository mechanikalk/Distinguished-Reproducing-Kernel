import OPFifthObstruction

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


/-- At twenty-five the square multiplier forces the fivefold
    return, but neither copy of five can supply its new prime. -/
theorem op_fifth_exclude {F : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F) (ff : am_mul Q e o F F g)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (pa : CountDvd Q e o p a)
    (base : DivisorRead Q e o m j u) (am : am_mul Q e o a m n)
    (free : ¬ CountDvd Q e o p m) (ga : am_mul Q e o g a u) : False := by
  obtain ⟨L,ke⟩ := (an_group w).reversible.toProbeSum.total k e
  obtain ⟨_,J,_,_,_,jj,fj⟩ := op_fifth_length w two three four five ff
    read odd perfect hp pow pa base am free ga ke
  have hf := op_five_prime w two three four five
  have ht := rc_succ (rc_succ (count_one w) two) three
  have hl := rc_succ ht four
  have fe := residue_symm (residue_add_multiple w (count_one w) hl (roc_live w ht four)
    (count_one w) (am_one_right w (cd_axis w hl)) (an_swap w five))
  obtain ⟨pd,of',_⟩ := op_fifth_length_parity w two three four hf fe
  have og : ¬ CountDvd Q e o d g := fun hit => (count_euclid w pd hf.1 hf.1 ff hit).elim of' of'
  obtain ⟨q,hq,qg,ne,_⟩ := op_fifth_obstruction w two three four five read odd perfect
    hp pow pa base am free (count_mul w hf.1 hf.1 ff) og ga ke (cd_add w fj fj jj)
  have miss := op_distinct_free w hf hq (fun eq => ne (am_rev eq))
  exact (count_euclid w hq hf.1 hf.1 ff qg).elim miss miss

/-- Excluding twenty-five raises the lower end of the common
    multiplier range by one. -/
theorem op_fifth_multiplier {F : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F) (ff : am_mul Q e o F F g)
    (ge : IntrinsicSum Q g e h)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (pa : CountDvd Q e o p a)
    (base : DivisorRead Q e o m j u) (am : am_mul Q e o a m n)
    (free : ¬ CountDvd Q e o p m) (hv : rc_count Q e o v) (av : am_mul Q e o a v u) :
    Within Q e o h v := by
  obtain ⟨x,hx,gx⟩ := op_class_multiplier w two three four five ff read odd perfect
    hp pow pa base am free hv av
  have nx : ¬ SameRow Q x o := fun xo =>
    op_fifth_exclude w two three four five ff read odd perfect hp pow pa base am free
      (am_move w (aq_comm w av (cd_axis w hv)) (am_rev ((rc_add_zero w xo).mp gx)) am_refl am_refl)
  exact op_many_succ w (show Smaller Q e o g v from ⟨x,hx,nx,gx⟩) ge

#print axioms op_fifth_exclude
#print axioms op_fifth_multiplier
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
