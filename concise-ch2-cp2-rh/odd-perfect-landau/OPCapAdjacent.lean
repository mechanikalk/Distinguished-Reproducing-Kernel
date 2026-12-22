import OPCapBase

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

/-- From xy ≤ xb+v obtain y ≤ b+v by enlarging the last
    summand to xv and cancelling the positive factor x. -/
theorem op_cap_adjacent_bound (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o) (hy : rc_count Q e o y)
    (hb : rc_count Q e o b) (hv : rc_count Q e o v)
    (xy : am_mul Q e o x y t) (xb : am_mul Q e o x b a)
    (av : IntrinsicSum Q a v s) (ts : Within Q e o t s)
    (bv : IntrinsicSum Q b v j) : Within Q e o y j := by
  obtain ⟨k,hk,ke⟩ := (rc_cases hx).resolve_left nx
  obtain ⟨r,_,xv⟩ := cd_mul w hx hv
  have hj := count_add w hb hv bv
  obtain ⟨u,_,xj⟩ := cd_mul w hx hj
  have vr := op_within_mul w hv ⟨k,hk,an_swap w ke⟩
    (am_one_right w (cd_axis w hv)) (aq_comm w xv (cd_axis w hv))
  have aa : Within Q e o a a := ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩
  exact op_limit_cancel w hx nx hy hj xy xj
    (within_trans w ts (op_limit_add w aa vr av (ag_distrib w bv xb xv xj)))

/-- Each signed comparison bounds the opposite power. The
    inequality CT ≤ Y supplies the same lower bound in both
    comparisons before cancelling C and T respectively. -/
theorem op_cap_adjacent {Y C T H H' X' : X} (w : rw_marked Q e o f M D P)
    (hv : rc_count Q e o v) (nv : ¬ SameRow Q v o) (hy : rc_count Q e o Y)
    (hc : rc_count Q e o C) (nc : ¬ SameRow Q C o)
    (ht : rc_count Q e o T) (nt : ¬ SameRow Q T o)
    (hh : rc_count Q e o H) (hh' : rc_count Q e o H')
    (_nh' : ¬ SameRow Q H' o) (he : ¬ SameRow Q H' e) (ce : ¬ SameRow Q C H)
    (ct : am_mul Q e o C T X') (xy : Within Q e o X' Y) (hd : am_mul Q e o H' T t)
    (vc : am_mul Q e o v C a) (vh : am_mul Q e o v H r) (vt : am_mul Q e o v t s)
    (signs : (CongruentCount Q e o Y a r ∨ ∃ z, IntrinsicSum Q a r z ∧ CountDvd Q e o Y z) ∧
      (CongruentCount Q e o Y s v ∨ ∃ z, IntrinsicSum Q s v z ∧ CountDvd Q e o Y z)) :
    (∃ i j, IntrinsicSum Q H e i ∧ am_mul Q e o v i j ∧ Within Q e o T j) ∧
    (∃ i j, IntrinsicSum Q H' e i ∧ am_mul Q e o v i j ∧ Within Q e o C j) := by
  have plus := (an_group w).reversible.toProbeSum.total
  have ve := am_one_right w (cd_axis w hv)
  constructor
  · obtain ⟨i,hi⟩ := plus H e
    obtain ⟨j,_,vi⟩ := cd_mul w hv (rc_succ hh hi)
    obtain ⟨u,ar⟩ := plus a r
    have hr := count_mul w hv hh vh
    have yr := op_cap_signed w hy (count_mul w hv hc vc) hr ar
      (fun eq => ce ((am_cancel w nv vc vh).mpr eq)) signs.1
    exact ⟨i,j,hi,vi,op_cap_adjacent_bound w hc nc ht hv hr ct
      (aq_comm w vc (cd_axis w hc)) ar (within_trans w xy yr)
      (an_swap w (ag_distrib w hi vh ve vi))⟩
  obtain ⟨i,hi⟩ := plus H' e
  obtain ⟨j,_,vi⟩ := cd_mul w hv (rc_succ hh' hi)
  obtain ⟨u,sv⟩ := plus s v
  have ne : ¬ SameRow Q s v := fun eq => he (factor_one w hh' ht
    (am_move w hd am_refl am_refl ((am_cancel w nv vt ve).mpr eq))).1
  have ys := op_cap_signed w hy (count_mul w hv (count_mul w hh' ht hd) vt) hv sv ne signs.2
  obtain ⟨b,hb,vb⟩ := cd_mul w hv hh'
  have tb := aq_comm w (am_compose w vb hd vt) (cd_axis w ht)
  exact ⟨i,j,hi,vi,op_cap_adjacent_bound w ht nt hc hb hv
    (aq_comm w ct (cd_axis w ht)) tb sv (within_trans w xy ys) (ag_distrib w hi vb ve vi)⟩

#print axioms op_cap_adjacent_bound
#print axioms op_cap_adjacent
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
