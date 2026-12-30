import OPFirstFamily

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


/-- At each index the shifted input b + Fj is at least Fj. Comparing
    the two products preserves the lower bound g^k · (2k)! for F = 2g. -/
theorem op_shift_lower {F B : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hg : rc_count Q e o g)
    (dg : am_mul Q e o d g F) (hb : rc_count Q e o b)
    (hk : rc_count Q e o k) (prod : OPBatch Q e o F b k u)
    (kk : IntrinsicSum Q k k m) (fact : OPFact Q e o m B)
    (pw : rpow_at Q e o g k t) (tb : am_mul Q e o t B v) :
    Within Q e o v u := by
  have hF := count_mul w (rc_succ (count_one w) two) hg dg
  have compare : ∃ y, OPBatch Q e o F o k y ∧ Within Q e o y u := by
    refine op_batch_induct prod (fun i z =>
      ∃ y, OPBatch Q e o F o i y ∧ Within Q e o y z) ?_ ?_
    · intro i z io ze
      exact ⟨z,fun _ start _ => start i z io ze,o,rc_null am_refl,
        (rc_add_zero w am_refl).mpr am_refl⟩
    rintro i j r x c s z h old ⟨y,prev,yz⟩ ij fj br xx ce sz
    have hj := rc_succ (op_batch_live w hF hb old).1 ij
    have hr := count_mul w hF hj fj
    have hx := count_add w hb hr br
    have hy := (op_batch_live w hF (rc_null am_refl) prev).2.1
    obtain ⟨a,ha,rr⟩ := cd_mul w hr hr
    obtain ⟨n,ae⟩ := (an_group w).reversible.toProbeSum.total a e
    obtain ⟨l,_,ny⟩ := cd_mul w (rc_succ ha ae) hy
    have rx : Within Q e o r x := ⟨b,hb,an_swap w br⟩
    have ns := (op_shift w (an_swap w ae) (an_swap w ce)).mpr
      (op_mul_limits w hx hr rx rx rr xx)
    have or' : IntrinsicSum Q o r r := an_swap w ((rc_add_zero w am_refl).mpr am_refl)
    exact ⟨l,op_batch_step prev ij fj or' rr ae ny,
      op_mul_limits w (rc_succ (count_mul w hx hx xx) ce) hy ns yz ny sz⟩
  obtain ⟨y,base,yu⟩ := compare
  exact within_trans w (op_batch_lower w two hg dg hk base kk fact pw tb) yu

#print axioms op_shift_lower
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
