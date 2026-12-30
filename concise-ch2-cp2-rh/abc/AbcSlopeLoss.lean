import AbcMomentLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f T E z r c k l u v a b : X}

/-- The extra factor E on the left can only enlarge the positive
    product T^(k+1) E^k. Cancel the common E^k in the strict comparison. -/
theorem abc_slope_loss (w : rw_marked Q e o f M D P)
    (hT : rc_count Q e o T) (nT : ¬ SameRow Q T o)
    (hE : rc_count Q e o E) (nE : ¬ SameRow Q E o)
    (hz : rc_count Q e o z) (TE : am_mul Q e o T E r) (Ez : am_mul Q e o E z c)
    (kl : IntrinsicSum Q k e l) (rl : rpow_at Q e o r l u)
    (ck : rpow_at Q e o c k v) (ex : Smaller Q e o u v)
    (Tl : rpow_at Q e o T l a) (zk : rpow_at Q e o z k b) :
    Smaller Q e o a b := by
  have ha := abc_power_count w hT Tl
  have hb := abc_power_count w hz zk
  have nu := abc_power_live w (count_mul w hT hE TE) (aq_live w TE nT nE) rl
  obtain ⟨j,Ek,hj,_⟩ := abc_power w hE nE (rpow_count ck)
  obtain ⟨i,El,_,_⟩ := abc_power w hE nE (rpow_count rl)
  have ai := (rpow_product w TE Tl El).mp rl
  have jb := (rpow_product w Ez Ek zk).mp ck
  obtain ⟨m,hm,aj⟩ := cd_mul w ha hj
  have jE := aq_comm w ((rpow_step w Ek kl).mp El) (cd_axis w hj)
  have mu := divisor_within w hm nu ⟨E,hE,am_compose w aj jE ai⟩
  refine (abc_order w hb ha).resolve_left ?_
  intro ba
  have vm := abc_mul_mono w hj ha (abc_within_self w j) ba jb (aq_comm w aj (cd_axis w hj))
  exact read_no_back w ex (within_trans w vm mu)

#print axioms abc_slope_loss
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
