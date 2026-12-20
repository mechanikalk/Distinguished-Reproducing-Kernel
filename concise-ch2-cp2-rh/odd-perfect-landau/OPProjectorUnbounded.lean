import OPProjectorEnd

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

/-- Extending survival through the square on unbounded inputs is
    exactly the unit-column problem. The power may be chosen freely
    at every endpoint, including the last. -/
theorem op_projector_unbounded (w : rw_marked Q e o f M D P) :
    (∀ j, rc_count Q e o j → ∃ x c n, rc_count Q e o x ∧ Smaller Q e o j x ∧
      am_mul Q e o x x c ∧ IntrinsicSum Q c e n ∧ CountPrime Q e o n) ↔
    (∀ j, rc_count Q e o j → ∃ x c n, rc_count Q e o x ∧ Smaller Q e o j x ∧
      am_mul Q e o x x c ∧ IntrinsicSum Q c e n ∧
      ∀ m v, Within Q e o x m → Within Q e o m c → OPBandProjector Q e o m v →
        ¬ CountDvd Q e o n v) := by
  have pos : ∀ j x, rc_count Q e o j → Smaller Q e o j x → ¬ SameRow Q x o := by
    rintro j x hj ⟨k,hk,nk,jk⟩ xo
    exact nk (ro_proper w (roc_nonnegative w hj) (roc_nonnegative w hk)
      ((ag_rows w am_refl am_refl xo).mp jk)).2
  constructor
  · intro many j hj
    obtain ⟨x,c,n,hx,jx,xx,ce,hn⟩ := many j hj
    refine ⟨x,c,n,hx,jx,xx,ce,?_⟩
    intro m v xm mc proj
    exact (op_projector_nonzero w proj hx (pos j x hj jx) xm xx ce).mpr
      ⟨n,hn,pairing_below w ce mc,cd_self w hn.1⟩
  intro many j hj
  obtain ⟨x,c,n,hx,jx,xx,ce,all⟩ := many j hj
  have hc := count_mul w hx hx xx
  obtain ⟨v,proj⟩ := op_projector_exists w hc
  have self : Within Q e o c c := ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩
  have cover := (op_projector_end w proj hx (pos j x hj jx) xx ce).mp
    (all c v (count_square_bound w hx xx) self proj)
  exact ⟨x,c,n,hx,jx,xx,ce,(count_image_prime w (rc_succ hc ce) (roc_live w hc ce)).mpr cover⟩

#print axioms op_projector_unbounded
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
