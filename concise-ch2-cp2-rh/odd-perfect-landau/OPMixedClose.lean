import OPMixedCycle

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

/-- If the first reading equals p then the two small values of v
    force the complementary reading into the two excluded cycles. -/
theorem op_mixed_close (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hr : CountPrime Q e o r) (rd : ¬ CountDvd Q e o r d)
    (pow : rpow_at Q e o r k a) (power : DivisorRead Q e o a h b)
    (hp : CountPrime Q e o p) (bp : SameRow Q b p)
    (second : DivisorRead Q e o x j u) (uv : SameRow Q u v)
    (pe : IntrinsicSum Q p e q) (hy : rc_count Q e o y) (dy : am_mul Q e o d y q)
    (hv : rc_count Q e o v) (yv : am_mul Q e o y v m) (ax : am_mul Q e o a x m)
    (odd : ¬ CountDvd Q e o d m) (free : ¬ CountDvd Q e o r x)
    (small : SameRow Q v a ∨ ∃ i, am_mul Q e o t a i ∧ SameRow Q v i) : False := by
  have yy := (ri_double w two).mp dy
  have vy := aq_comm w yv (cd_axis w hv)
  rcases small with va|⟨i,ta,vi⟩
  · have xy := (am_cancel w power.1 ax (am_move w vy va am_refl am_refl)).mpr am_refl
    exact op_carry_cycle w two three hr rd pow power hp bp second (am_trans uv va) pe
      ((ag_rows w xy xy am_refl).mpr yy)
  have ha := (count_read_counts w power.2).1
  have hx := (count_read_counts w second.2).1
  obtain ⟨l,_,ty⟩ := cd_mul w (rc_succ (rc_succ (count_one w) two) three) hy
  have al := op_reassociate w (aq_comm w ta (cd_axis w ha)) ty
    (am_move w vy vi am_refl am_refl)
  have tx := am_move w ty am_refl am_refl ((am_cancel w power.1 al ax).mpr am_refl)
  have ox : ¬ CountDvd Q e o d x := fun dx =>
    odd (cd_trans w dx ⟨a,ha,aq_comm w ax (cd_axis w hx)⟩)
  have rt : ¬ SameRow Q r t := fun eq =>
    free ⟨y,hy,am_move w tx (am_rev eq) am_refl am_refl⟩
  exact op_mixed_cycle w two three hr rd pow power hp bp hy yy pe tx second
    (am_move w ta am_refl am_refl (am_rev (am_trans uv vi))) ox rt

#print axioms op_mixed_close
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
