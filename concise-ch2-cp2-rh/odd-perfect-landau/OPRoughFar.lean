import OPRoughWindow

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


/-- Take the number of copies equal to the first power bound.
    Each mark has x > b, Rx < p, Rq ≤ x, and x ≤ 2^(C Y³) with
    R ≥ Y = 2^(4(b+1)). There can still be a nonunit q above b+1. -/
theorem op_rough_far (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d) :
    ∃ C, rc_count Q e o C ∧ (¬ SameRow Q C o) ∧
    ∀ b, rc_count Q e o b → ∃ t l B i Y U V W Z R q S z, IntrinsicSum Q d e t ∧
      IntrinsicSum Q t e l ∧ IntrinsicSum Q b e B ∧ am_mul Q e o l B i ∧
      rpow_at Q e o d i Y ∧ am_mul Q e o Y Y U ∧ am_mul Q e o U Y V ∧
      am_mul Q e o C V W ∧ rpow_at Q e o d W Z ∧
      rc_count Q e o R ∧ Smaller Q e o b Y ∧ Within Q e o Y R ∧
      rc_count Q e o q ∧ (¬ SameRow Q q o) ∧ OPClean Q e o q ∧
      (SameRow Q q e ∨ Smaller Q e o B q) ∧
      (∀ y, rc_count Q e o y → CountDvd Q e o y q → Within Q e o y B → SameRow Q y e) ∧
      OPRowProduct Q e o S Y z ∧ ∀ p, S p → OPLogMark Q e o d b R Z o Z p q := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨t,three⟩ := plus d e
  obtain ⟨l,four⟩ := plus t e
  obtain ⟨C,hC,nC,choose⟩ := op_rough_window w two three four
  refine ⟨C,hC,nC,?_⟩
  intro b hb
  obtain ⟨B,i,Y,U,be,li,dy,yy,by',scan⟩ := choose b hb
  have hY := op_period_power_count w (rc_succ (count_one w) two) dy
  obtain ⟨V,W,Z,R,q,S,z,uy,cv,pw,hR,yr,hq,nq,clean,small,rows,each⟩ :=
    scan Y hY (op_pow_live w (roc_live w (count_one w) two) dy)
  have hit : SameRow Q q e ∨ Smaller Q e o B q := (op_bound w hq (rc_succ hb be)).elim
    (fun le => .inl (small q hq (cd_self w hq) le)) (fun gt => .inr gt)
  exact ⟨t,l,B,i,Y,U,V,W,Z,R,q,S,z,three,four,be,li,dy,yy,uy,cv,pw,hR,by',yr,
    hq,nq,clean,hit,small,rows,each⟩

#print axioms op_rough_far
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
