import AbcDirectReturn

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

variable {N I B : X}

/-- A common coefficient on the interval q ≤ Ns. -/
theorem abc_direct_low (w : rw_marked Q e o f M D P)
    (hq : rc_count Q e o q) (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o)
    (hN : rc_count Q e o N) (nN : ¬ SameRow Q N o)
    (kl : IntrinsicSum Q k e l) (Nl : rpow_at Q e o N l I)
    (Ns : am_mul Q e o N s B) (small : Within Q e o q B) :
    AbcEstimate Q e o q s k I := by
  refine abc_fold_slack w hs hN Ns kl Nl ?_
  rintro x y z ⟨qk,⟨j,kj,Bj⟩,ey⟩
  have hB := count_mul w hN hs Ns
  have Bz := rpow_move w Bj am_refl am_refl (am_congr w am_one_left ey am_refl am_refl)
  obtain ⟨u,_,Bk,_⟩ := rpow_total w (cd_axis w hB) (rpow_count qk)
  exact within_trans w (abc_power_mono w hq hB small qk Bk)
    (abc_index_power w hB (aq_live w Ns nN ns) ⟨e,count_one w,kj⟩ Bk Bz)

#print axioms abc_direct_low
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
