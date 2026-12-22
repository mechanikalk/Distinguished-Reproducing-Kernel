import OPFocusRows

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


/-- If a prime brings the cube within a fixed factor of the
    endpoint, a second occurrence would violate the bound for
    the square of that full dividing power. -/
theorem op_focus_base {K : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hK : rc_count Q e o K) :
    ∃ L, rc_count Q e o L ∧
    ∀ n c s p m a y x, DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) →
      IntrinsicSum Q n n s → Smaller Q e o L n → CountPrime Q e o p →
      rc_count Q e o m → am_mul Q e o p m n → am_mul Q e o p p a →
      am_mul Q e o p a y → am_mul Q e o K y x → Within Q e o n x → ¬ CountDvd Q e o p m := by
  obtain ⟨_,_,_,L,_,_,_,_,_,hl,cap⟩ := op_cap_beyond w two hK
  refine ⟨L,hl,?_⟩
  rintro n c s p m a y x read odd perfect high hp _ pm pp pa ky nx ⟨k,hk,pk⟩
  have ha := count_mul w hp.1 hp.1 pp
  obtain ⟨h,hh,aa⟩ := cd_mul w ha ha
  obtain ⟨z,_,kh⟩ := cd_mul w hK hh
  have pow := rpow_succ (rpow_one w (cd_axis w hp.1)) two pp
  have drop := cap n c s p d a h z read odd perfect high hp pow (roc_live w (count_one w) two)
    ⟨k,hk,am_compose w pp pk pm⟩ aa kh
  have pl := op_isolate_gap w hp.1 hp.2.1 hp.1 pp
  have yh := op_within_mul w ha pl (aq_comm w pa (cd_axis w ha)) aa
  exact read_no_back w drop (within_trans w nx (op_within_mul w hK yh ky kh))

#print axioms op_focus_base
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
