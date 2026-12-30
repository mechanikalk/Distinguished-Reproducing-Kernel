import AbcFanDivisor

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

variable {F H A J K W Z : X}

/-- The window and the two moduli are computed from a gap of
    coprime squares and the degree. No selected height is required. -/
def AbcFanWindow (Q : X → X → Prop) (e o F p l m u v : X) : Prop :=
  ∃ r A, rc_count Q e o r ∧ (¬ SameRow Q r o) ∧ CountDvd Q e o F r ∧
    AbcFanGap Q e o p r u ∧ am_mul Q e o p r l ∧ am_mul Q e o p l m ∧
    rpow_at Q e o F p A ∧ am_mul Q e o A u v

/-- The number of observed squares may grow with the chosen index.
    Only the ratio j/W has to exceed any prescribed positive K. -/
def AbcFanSparse (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ K, rc_count Q e o K → (¬ SameRow Q K o) →
    ∃ j W H, rc_count Q e o j ∧ (¬ SameRow Q j o) ∧ rc_count Q e o W ∧
      (¬ SameRow Q W o) ∧ am_mul Q e o K W H ∧ Smaller Q e o H j ∧
      ∀ d F t p, IntrinsicSum Q e e d → am_mul Q e o d d F →
        rpow_at Q e o d t p → Smaller Q e o W p →
        ∃ Z, rc_count Q e o Z ∧ (¬ SameRow Q Z o) ∧
          ∀ l m u v x, rc_count Q e o u → Smaller Q e o Z u →
            AbcFanWindow Q e o F p l m u v → AbcFirstInput Q e o j v x →
            AbcAtMost Q e o W (fun c a b =>
              SameRow Q c a ∧ SameRow Q c b ∧ AbcFanDivisor Q e o l u v x c)

/-- Test a single degree p and index j with Kp ≤ j+1.
    No bound on the number of divisors of the input is requested. -/
def AbcFanOmit (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ K, rc_count Q e o K → (¬ SameRow Q K o) →
    ∃ d F t p j i H Z, IntrinsicSum Q e e d ∧ am_mul Q e o d d F ∧
      rpow_at Q e o d t p ∧ rc_count Q e o j ∧ (¬ SameRow Q j o) ∧
      IntrinsicSum Q j e i ∧ am_mul Q e o p K H ∧ Within Q e o H i ∧
      rc_count Q e o Z ∧ (¬ SameRow Q Z o) ∧
      ∀ l m u v x, rc_count Q e o u → Smaller Q e o Z u →
        AbcFanWindow Q e o F p l m u v → AbcFirstInput Q e o j v x →
        ¬ AbcFanFull Q e o l m u v x

/-- A fixed common input bounds the square of every divisor of
    the first input at every cutoff, even before stabilization. -/
theorem abc_fan_ceiling (w : rw_marked Q e o f M D P)
    (one : AbcColumnUnit Q e o (AbcEarlyHeight Q e o j)) :
    ∃ Z, rc_count Q e o Z ∧ (¬ SameRow Q Z o) ∧
      ∀ l u v x c, AbcFirstInput Q e o j v x → AbcFanDivisor Q e o l u v x c →
        Within Q e o u Z := by
  obtain ⟨y,hy,ny,all⟩ := one
  obtain ⟨Z,hZ,yy⟩ := cd_mul w hy hy
  refine ⟨Z,hZ,aq_live w yy ny ny,?_⟩
  rintro l u v x c first ⟨⟨z,hz,zx,zz⟩,uc,_⟩
  have pass : AbcFirstPass Q e o j v y := by
    refine (abc_first_motion w hy).mpr ?_
    intro i n hi ret a ha _ pick
    have copy := pick
    obtain ⟨_,_,_,_,_,_,_,hA,hB,nA,_,sum,_⟩ := copy
    exact all i n hi ret a ha (abc_add_live w hA hB nA sum) pick
  have zy := cd_trans w zx ((first.2.2 y hy).mp pass)
  exact within_trans w uc (divisor_within w (count_mul w hz hz zz) (aq_live w yy ny ny)
    (abc_dvd_product w zy zy zz yy))

theorem abc_fan_sparse (w : rw_marked Q e o f M D P)
    (bound : AbcUniform Q e o) : AbcFanSparse Q e o := by
  intro K hK _
  obtain ⟨j,Kj⟩ := (an_group w).reversible.toProbeSum.total K e
  have hj := rc_succ hK Kj
  have nj := roc_live w hK Kj
  obtain ⟨Z,hZ,nZ,all⟩ := abc_fan_ceiling w ((abc_column_identify w).mp bound j hj nj)
  have he := count_one w
  refine ⟨j,e,K,hj,nj,he,am_one_live w,am_one_right w (cd_axis w hK),
    ⟨e,he,am_one_live w,Kj⟩,?_⟩
  intro d F t p _ _ _ _
  refine ⟨Z,hZ,nZ,?_⟩
  intro l m u v x _ Zu _ first n T hn list _
  rcases hs_row_cases w n o with no|nn
  · exact ⟨e,he,an_swap w ((rc_add_zero w no).mpr am_refl)⟩
  obtain ⟨c,_,_,_,_,_,read⟩ := list o (rc_null am_refl)
    ⟨n,hn,nn,an_swap w ((rc_add_zero w am_refl).mpr am_refl)⟩
  exact (read_no_back w Zu (all l u v x c first read)).elim

#print axioms AbcFanWindow
#print axioms AbcFanSparse
#print axioms AbcFanOmit
#print axioms abc_fan_ceiling
#print axioms abc_fan_sparse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
