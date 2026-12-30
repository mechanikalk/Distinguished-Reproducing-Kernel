import OPQuintMin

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

/-- Any count dividing the input is missed simultaneously
    by all immediate images containing the returned count. -/
theorem op_column_omit (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (zx : CountDvd Q e o z x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e n) :
    CountCoprime Q e o z n ∧
    ∀ p A B, pmv_pair Q A B → A e p →
      ImmediateRowImage Q (rc_count Q e o) (RowMoved Q (rc_count Q e o) A) →
      RowMoved Q (rc_count Q e o) A n → ¬ RowMoved Q (rc_count Q e o) A z := by
  have cop : CountCoprime Q e o z n := by
    intro c hc cz cn
    have ca := cd_trans w (cd_trans w cz zx) (show CountDvd Q e o x a from ⟨x,hx,xx⟩)
    obtain ⟨j,hj,cj⟩ := cd_diff w hc (count_one w) ca cn ae
    exact (factor_one w hc hj cj).1
  refine ⟨cop,?_⟩
  intro p A B pair ep imm hit az
  have hp := (count_prime_motion w).mpr ⟨A,B,pair,ep,imm⟩
  exact hp.2.2.1 (cop p hp.1 ((count_image_action w pair ep z).mp az)
    ((count_image_action w pair ep n).mp hit))

#print axioms op_column_omit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
