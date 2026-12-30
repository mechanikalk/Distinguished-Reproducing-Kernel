import OPQuadNext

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

/-- The unit cofactor leaves at least nine copies in v. Away
    from three, the ninefold exclusion gives a tenth. At three,
    oddness and the two omitted multiples give twelve. -/
theorem op_quad_unit {F : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q t d F)
    (hr : CountPrime Q e o r) (odd : ¬ CountDvd Q e o d r)
    (pow : rpow_at Q e o r k a) (power : DivisorRead Q e o a h b)
    (hp : CountPrime Q e o p) (bp : SameRow Q b p)
    (second : DivisorRead Q e o x j u) (uv : SameRow Q u v)
    (pe : IntrinsicSum Q p e q) (hy : rc_count Q e o y) (dy : am_mul Q e o d y q)
    (hv : rc_count Q e o v) (yv : am_mul Q e o y v m) (ax : am_mul Q e o a x m)
    (om : ¬ CountDvd Q e o d m) (free : ¬ CountDvd Q e o r x)
    (ov : ¬ CountDvd Q e o d v) (av : CountDvd Q e o a v)
    (eight : am_mul Q e o l d i) (ip : am_mul Q e o i p z) : Smaller Q e o z v := by
  have plus := (an_group w).reversible.toProbeSum.total
  have one := count_one w
  have hd := rc_succ one two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have ha := (count_read_counts w power.2).1
  obtain ⟨tr,alts⟩ := op_odd_prime_gap w two three five hr odd
  have rd : ¬ CountDvd Q e o r d := fun hit =>
    read_no_back w ⟨e,one,am_one_live w,three⟩
      (within_trans w tr (divisor_within w hr.1 (roc_live w one two) hit))
  obtain ⟨S,six⟩ := plus t t
  obtain ⟨R,seven⟩ := plus t l
  obtain ⟨N,hN,tt⟩ := cd_mul w ht ht
  obtain ⟨c,_,na⟩ := cd_mul w hN ha
  obtain ⟨U,eleven⟩ := plus N d
  obtain ⟨E,T,B,_,_,ne,df,ue,lt⟩ := op_nine_scale w two three four five six seven tt eleven
  have low := op_hept_min w two three four five six seven hr rd pow power hp bp second uv
    pe hy dy hv yv ax om free av tt na
  rcases hs_row_cases w r t with rt|diff
  · have miss : ¬ CountDvd Q e o t x := fun tx => free (cd_move w tx (am_rev rt) am_refl)
    have hu := count_add w hN hd eleven
    obtain ⟨g,_,ua⟩ := cd_mul w hu ha
    obtain ⟨n,_,ba⟩ := cd_mul w (rc_succ hu ue) ha
    have gv := op_nine_more w two ht (count_add w ht hd five) ha power.1 hy hv yv ax
      miss ov av tt ne df eleven na ua low
    apply op_quad_compare w hr pow power bp hv hl (roc_live w ht four) hd three tr eight lt ip ba
    refine op_quad_next w ha hu av ue ua ba gv ?_
    intro eq
    exact op_quad_eleven w two three tt eleven (rpow_move w pow rt am_refl am_refl) power hp bp
      second uv pe hy dy hv yv ax om miss ov (am_move w ua am_refl am_refl eq)
  obtain ⟨n,_,ta⟩ := cd_mul w (rc_succ hN ne) ha
  apply op_quad_compare w hr pow power bp hv hd (roc_live w one two) hl
    (bezout_translate w two four five) (alts.resolve_left diff) (aq_comm w eight (cd_axis w hd)) df ip ta
  refine op_quad_next w ha hN av ne na ta low ?_
  intro eq
  have nv := am_move w na am_refl am_refl eq
  obtain ⟨s,_,ny⟩ := cd_mul w hN hy
  have az := op_reassociate w (aq_comm w nv (cd_axis w ha)) ny (aq_comm w yv (cd_axis w hv))
  have nx := am_move w ny am_refl am_refl ((am_cancel w power.1 az ax).mpr am_refl)
  have ox : ¬ CountDvd Q e o d x := fun dx =>
    om (cd_trans w dx ⟨a,ha,aq_comm w ax (cd_axis w (count_read_counts w second.2).1)⟩)
  exact op_tri_cycle w two three four hr rd pow power hp bp hy ((ri_double w two).mp dy)
    pe nx second (am_move w nv am_refl am_refl (am_rev uv)) ox diff tt

#print axioms op_quad_unit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
