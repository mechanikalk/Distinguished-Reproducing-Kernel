import BranchScaleTower

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q M D P R S T : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c d n t u v x y z : X}

variable {A B U V W : X → X → Prop} {i j k m : X}
variable {F G H : (X → X → Prop) → Prop} {l p q h : X}
variable {Y Z C E : X → X → Prop}

/-- One further index squares this count. Its double also
    fits because the depth being doubled already contains the unit. -/
theorem branch_scale_square (w : rw_marked Q e o f M D P) :
    let tower := fun t i n => ∃ x, rpow_at Q e o t i x ∧ rpow_at Q e o t x n
    ∀ t i x j y, IntrinsicSum Q e e t → tower t i x → tower t j y → IntrinsicSum Q i e j →
      am_mul Q e o x x y ∧ ∃ u, IntrinsicSum Q x x u ∧ ¬ ro_less Q e o y u := by
  intro tower
  rintro t i x j y two ⟨a,ia,ax⟩ ⟨b,jb,byPow⟩ step
  have ab := ad_right w (an_group w) two am_one_left am_one_left ((rpow_step w ia step).mp jb)
  obtain ⟨c,u,next,xx,cu⟩ := branch_double_depth w t a x two ax
  refine ⟨(rpow_add_iff w ax ax ab).mp byPow,u,xx,?_⟩
  intro smaller
  have ha := rpow_count ax
  have he : rc_count Q e o e :=
    rc_succ (rc_null am_refl) (((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1)
  have bc := (branch_depth_order w t b y c u two byPow cu).mpr smaller
  have ae := (branch_prefix_order w a e a c b ha he ha next ab).mpr bc
  exact (branch_positive_power w (ro_rise w (ro_unit w).1 (ro_unit w) two) ia).2
    (branch_first w ha ae)

#print axioms branch_scale_square
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
