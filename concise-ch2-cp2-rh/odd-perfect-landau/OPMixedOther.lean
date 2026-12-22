import OPMixedFar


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


/-- A prime different from p either supplies the first sum itself
    or lies in the residual scan. In both cases its h-th power
    lies strictly below A. In the latter case the entire prime
    power in n satisfies that comparison. -/
theorem op_mixed_other {A R : X} (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hm : rc_count Q e o m) (pm : am_mul Q e o p m n)
    (hr : CountPrime Q e o r) (pow : rpow_at Q e o r k A)
    (hR : rc_count Q e o R) (ar : am_mul Q e o A R m)
    (hh : rc_count Q e o h) (dh : IntrinsicSum Q h h v) (vk : Smaller Q e o v k)
    (rows : OPMixedRows Q e o r k A u R h v)
    (hq : CountPrime Q e o q) (qn : CountDvd Q e o q n) (diff : ¬ SameRow Q p q) :
    (∀ z, rpow_at Q e o q h z → Smaller Q e o z A) ∧
    ((¬ SameRow Q r q) → ∀ i Y W, rpow_at Q e o q i Y → CountDvd Q e o Y n →
      rpow_at Q e o Y h W → Smaller Q e o W A) := by
  have hA := op_period_power_count w hr.1 pow
  have hk := rpow_count pow
  rcases hs_row_cases w r q with eq|ne
  · refine ⟨?_,fun miss => (miss eq).elim⟩
    intro z qh
    obtain ⟨a,ha,ae⟩ := (rc_cases hr.1).resolve_left hr.2.1
    have er : Smaller Q e o e r := ⟨a,ha,fun ao =>
      hr.2.2.1 (am_rev ((rc_add_zero w ao).mp (an_swap w ae))),an_swap w ae⟩
    exact op_pow_rise w hr.1 er (rpow_move w qh (am_rev eq) am_refl am_refl) pow
      (op_limit_strict w hh hk ⟨h,hh,dh⟩ vk)
  have qp := op_distinct_free w hp hq diff
  have qa : ¬ CountDvd Q e o q A := fun hit =>
    (multiplicity_support w hq ((multiplicity_power w hr pow q).2 ne)).mp hit am_refl
  have qm := (count_euclid w hq hp.1 hm pm qn).resolve_left qp
  have qr := (count_euclid w hq hA hR ar qm).resolve_left qa
  obtain ⟨j,Y,l,b,x,B,g,y,W,tj,full,scan,_,_,_,_,_,_,_,_,bw,wa,_⟩ := rows q hq qr
  have short : ∀ i V Z, rpow_at Q e o q i V → CountDvd Q e o V R →
      rpow_at Q e o V h Z → Smaller Q e o Z A := by
    intro i V Z qi vr vz
    have ij := (multiplicity_greatest w hq tj).2 i V qi vr
    have vy := op_cap_envelope_exp w hq.1 hq.2.1 qi full ij
    have hv := op_period_power_count w hq.1 qi
    have vb := within_trans w vy (op_sum_bound w scan)
    exact op_limit_strict w (op_period_power_count w hv vz) hA
      (op_pow_base w hv vz bw vb) wa
  exact ⟨fun z => short e q z (rpow_one w (cd_axis w hq.1)) qr,
    fun _ i V Z qi vn => short i V Z qi (op_power_cancel w hq qi hA hR qa ar
      (op_power_cancel w hq qi hp.1 hm qp pm vn))⟩

#print axioms op_mixed_other
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
