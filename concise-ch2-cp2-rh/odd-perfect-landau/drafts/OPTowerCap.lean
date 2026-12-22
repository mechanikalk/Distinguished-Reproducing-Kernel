import OPTowerFar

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


/-- At most m distinct prime rows each supply at most v copies of r.
    Remove a full power to reduce the row count and add its exponent
    to the exponent from the remaining divisor reading. -/
theorem op_tower_cap {C : X} (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (pow : rpow_at Q e o r k a)
    (read : DivisorRead Q e o C c a) (few : OPFew Q e o C m)
    (hv : rc_count Q e o v) (mv : am_mul Q e o m v t)
    (cap : ∀ q j y i b x, CountPrime Q e o q → rpow_at Q e o q j y →
      (¬ SameRow Q j o) → CountDvd Q e o y C → DivisorRead Q e o y i b →
      rpow_at Q e o r x b → Within Q e o x v) :
    Within Q e o k t := by
  have hC := (count_read_counts w read.2).1
  refine row_count_descent w (fun n => ∀ c a k m t, CountDvd Q e o n C →
    rpow_at Q e o r k a → DivisorRead Q e o n c a → OPFew Q e o n m →
    am_mul Q e o m v t → Within Q e o k t) ?_ hC c a k m t (cd_self w hC) pow read few mv
  intro n hn ih c a k m t nc rk scan rows mt
  rcases hs_row_cases w n e with ne|diff
  · have ae := (divisor_read_unique w scan (readings_unit w).1 ne).2
    have ro := rpow_move w (rpow_zero (cd_axis w hr.1)) am_refl am_refl (am_rev ae)
    have ko := tally_unique w (hit_weight w r)
      ((multiplicity_power w hr rk r).1 am_refl) ((multiplicity_power w hr ro r).1 am_refl)
    exact ⟨t,count_mul w rows.1 hv mt,an_swap w ((rc_add_zero w ko).mpr am_refl)⟩
  obtain ⟨q,hq,qn⟩ := count_prime_factor w hn scan.1 diff
  obtain ⟨j,y,s,i,b,h,u,tall,qy,ys,free,power,base,_,bu⟩ := op_split_read w hq scan
  obtain ⟨hy,_,hb⟩ := count_read_counts w power.2
  obtain ⟨hs,_,hu⟩ := count_read_counts w base.2
  have sy := aq_comm w ys (cd_axis w hs)
  have sn : CountDvd Q e o s n := ⟨y,hy,sy⟩
  have nj := (multiplicity_support w hq tall).mp qn
  have ny : ¬ SameRow Q y e := fun ye =>
    free (cd_move w qn am_refl (am_congr w ys am_one_left ye am_refl))
  obtain ⟨x,rx⟩ := op_local_factor w hr rk hb ⟨u,hu,bu⟩
  obtain ⟨l,rl⟩ := op_local_factor w hr rk hu ⟨b,hb,aq_comm w bu (cd_axis w hu)⟩
  have xv := cap q j y i b x hq qy nj (cd_trans w ⟨s,hs,ys⟩ nc) power rx
  obtain ⟨g,ge,rest⟩ := op_tail_remove w rows hq qn sn free
  obtain ⟨z,_,gv⟩ := cd_mul w rest.1 hv
  have lz := ih s hs (cd_drop w hs hy scan.1 sy ny) h u l g z (cd_trans w sn nc) rl base rest gv
  obtain ⟨p,xl⟩ := (an_group w).reversible.toProbeSum.total x l
  have pk := tally_unique w (hit_weight w r)
    ((multiplicity_power w hr (rpow_add w rx rl xl bu) r).1 am_refl)
    ((multiplicity_power w hr rk r).1 am_refl)
  exact op_limit_add w lz xv (an_swap w ((ag_rows w am_refl am_refl pk).mp xl))
    (ad_right w (an_group w) ge gv am_one_left mt)

#print axioms op_tower_cap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
