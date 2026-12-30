import AbcFirstProduct
import AbcFirstLeast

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

variable {N Y U V I Z H : X}

/-- Use the height listing, once per height irrespective of the
    number of decompositions. The resulting power controls all
    lesser cutoffs and all lesser indices simultaneously. -/
theorem abc_first_bound (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (hY : rc_count Q e o Y) (nY : ¬ SameRow Q Y o)
    (hU : rc_count Q e o U)
    (few : AbcAtMost Q e o U (fun c d f' => SameRow Q c d ∧ SameRow Q c f' ∧ Within Q e o c Y ∧
      ∃ j, rc_count Q e o j ∧ Within Q e o j k ∧ AbcEarlyHeight Q e o j c)) :
    ∃ H, rpow_at Q e o Y U H ∧ ∀ i h x, Within Q e o i k → Within Q e o h Y →
      AbcFirstInput Q e o i h x → Within Q e o x H := by
  obtain ⟨j,u,p,hj,hu,nu,Yp,up,all,R,listed,sep⟩ := abc_first_product w hk hY nY
  have jU : Within Q e o j U := by
    refine few j (fun i c _ _ => R i c) hj ?_ ?_
    · intro i hi ij
      obtain ⟨c,ic,cY,hit⟩ := listed i hi ij
      exact ⟨c,c,c,ic,am_refl,am_refl,cY,k,hk,abc_within_self w k,hit⟩
    exact fun i l c _ _ d _ _ ic ld cd _ _ => sep i l c d ic ld cd
  obtain ⟨H,YU,_⟩ := abc_power w hY nY hU
  refine ⟨H,YU,?_⟩
  intro i h x ik hY' first
  obtain ⟨z,_,uu⟩ := cd_mul w hu hu
  have pass : AbcFirstPass Q e o i h u := by
    refine ⟨z,uu,?_⟩
    intro c hc ch hit
    exact cd_trans w (all c hc (within_trans w ch hY') (abc_quiet_lower w hk ik hit)) ⟨u,hu,uu⟩
  have xu := divisor_within w first.1 nu ((first.2.2 u hu).mp pass)
  exact within_trans w xu (within_trans w up (abc_index_power w hY nY jU Yp YU))

/-- A sub-square-root exponent is supplied at every sufficiently
    large scale. It can still grow with the scale. -/
def AbcFirstBound (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ k, rc_count Q e o k → (¬ SameRow Q k o) →
    ∃ Z, rc_count Q e o Z ∧ (¬ SameRow Q Z o) ∧
      ∀ N, rc_count Q e o N → Smaller Q e o Z N →
        ∃ Y U V H, IntrinsicSum Q N N Y ∧ rc_count Q e o U ∧
          am_mul Q e o U U V ∧ Smaller Q e o V N ∧ rpow_at Q e o Y U H ∧
          ∀ i h x, Within Q e o i k → Within Q e o h Y →
            AbcFirstInput Q e o i h x → Within Q e o x H

theorem abc_first_scale (w : rw_marked Q e o f M D P) : AbcFirstBound Q e o := by
  intro k hk nk
  obtain ⟨_,_,_,_,_,_,_,_,_,_,Z,_,hZ,nZ,all⟩ :=
    (abc_quiet_laws w).2 k e hk nk (count_one w) (am_one_live w)
  refine ⟨Z,hZ,nZ,?_⟩
  intro N hN ZN
  obtain ⟨Y,U,_,_,NN,data,few,_⟩ := all N hN ZN
  obtain ⟨hU,_,_,_,_,_,_,⟨_,V,_,_,_,UU,VN,_⟩,_⟩ := data
  have nN := (abc_digits_base_live w (show Smaller Q e o e N from
    abc_smooth_above w (count_one w) hN (divisor_within w (count_one w) nZ
      ⟨Z,hZ,am_one_left⟩) ZN))
  obtain ⟨H,YU,each⟩ := abc_first_bound w hk (count_add w hN hN NN)
    (abc_add_live w hN hN nN NN) hU few
  exact ⟨Y,U,V,H,NN,hU,UU,VN,YU,each⟩

#print axioms abc_first_bound
#print axioms AbcFirstBound
#print axioms abc_first_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
