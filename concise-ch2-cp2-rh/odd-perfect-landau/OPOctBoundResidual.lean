import OPOctBoundReturn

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

/-- When 5r = 9b and the reading at r is 3a, the inequality
    9a ≤ 5r ≤ 6r gives 3a ≤ 2r. Remove x from the input and its
    reading from the output. The remaining reading is at most
    twice its input and a is at most r. -/
theorem op_oct_residual {F N : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F) (tt : am_mul Q e o t t N)
    (first : DivisorRead Q e o a h b) (nb : am_mul Q e o N b m)
    (fr : am_mul Q e o F r m) (ta : am_mul Q e o t a u)
    (second : DivisorRead Q e o x i z) (xv : am_mul Q e o x v r)
    (zs : am_mul Q e o z s u) (hv : rc_count Q e o v) (hs : rc_count Q e o s)
    (vv : IntrinsicSum Q v v j) : Within Q e o a r ∧ Within Q e o s j := by
  have one := count_one w
  have hd := rc_succ one two
  have ht := count_prime_three w two three
  have ha := (count_read_counts w first.2).1
  have hx := (count_read_counts w second.2).1
  have hr := count_mul w hx hv xv
  obtain ⟨S,six⟩ := (an_group w).reversible.toProbeSum.total t t
  have fs : Within Q e o F S := ⟨e,one,bezout_translate w three (az_rotate w four two five) six⟩
  obtain ⟨D',hD,dr⟩ := cd_mul w hd hr
  obtain ⟨Y,_,td⟩ := cd_mul w ht.1 hD
  have sr := am_compose w (aq_comm w ((ri_double w two).mpr six) (cd_axis w ht.1)) dr td
  have my := op_within_mul w hr fs (aq_comm w fr (cd_axis w hr)) (aq_comm w sr (cd_axis w hr))
  obtain ⟨A,_,na⟩ := cd_mul w (count_mul w ht.1 ht.1 tt) ha
  have am := op_within_mul w (count_mul w ht.1 ht.1 tt) (op_sum_bound w first) na nb
  have ud := op_limit_cancel w ht.1 ht.2.1 (count_mul w ht.1 ha ta) hD
    (op_reassociate w tt ta na) td (within_trans w am my)
  obtain ⟨B,_,da⟩ := cd_mul w hd ha
  have ar := op_limit_cancel w hd (roc_live w one two) ha hr da dr
    (op_target_bound w ha ⟨e,one,three⟩ da ta ud)
  obtain ⟨C,_,xs⟩ := cd_mul w hx hs
  obtain ⟨H,_,xj⟩ := cd_mul w hx (count_add w hv hv vv)
  have xd := am_move w xj am_refl am_refl
    ((an_group w).single (ag_distrib w vv xv xv xj) ((ri_double w two).mp dr))
  exact ⟨ar,op_limit_cancel w hx second.1 hs (count_add w hv hv vv) xs xd
    (op_target_bound w hs (op_sum_bound w second) xs zs ud)⟩

#print axioms op_oct_residual
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
