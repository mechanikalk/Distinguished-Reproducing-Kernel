import ThermalSumCut

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- At the first output the diagonal is (1+1)^3, hence a count.
    Its powers exceed all scalar gains exactly when counts do. -/
theorem thermal_first_powers (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z) (kd : K e e d) :
    (∀ m, ro_positive Q e o m → ∃ k h, rpow_at Q e o d k h ∧ ro_less Q e o m h) ↔
    ∀ m, ro_positive Q e o m → ∃ i, rc_count Q e o i ∧ ro_less Q e o m i := by
  obtain ⟨t,plus,c,tt,tc⟩ := (hs_compact w).mp ((k' _ _ _).mp kd)
  have one := norm_pair_axis w (p:=e) (n:=e) ⟨e,am_star_one,am_one_left⟩
  have two := (shell_equations (m:=o) w one).1.mp plus
  have ct := rc_succ (count_one w) two
  have cd := count_mul w ct (count_mul w ct ct tt) tc
  constructor
  · intro high m pm
    obtain ⟨k,h,dk,mh⟩ := high m pm
    refine ⟨h,?_,mh⟩
    refine rpow_induct dk (fun _ y => rc_count Q e o y) ?_ ?_
    · exact fun _ _ _ ye => count_move w (count_one w) (am_rev ye)
    exact fun _ _ _ _ _ cy _ xy => count_mul w cd cy xy
  intro cover m pm
  obtain ⟨i,ci,mi⟩ := cover m pm
  obtain ⟨h,_,di,_⟩ := rpow_total w (am_star_axis w (rc_self w cd)) ci
  have ko := (k' o o e).mpr (ac_unit w (ap_zero w o)).1
  exact ⟨i,h,di,ro_trans w mi (thermal_dominate w two (thermal_floor w k' two ko kd) di)⟩

/-- Every finite sum lying strictly below L prevents convergence to
    a value Z strictly above L. Use the scalar gain Z/(Z-L). -/
theorem thermal_no_larger (w : rw_marked Q e o f M D P)
    (sums : ∀ n, rc_count Q e o n → ∃ A, ShellSum Q e o q R S n A)
    (bound : ∀ n A, rc_count Q e o n → ShellSum Q e o q R S n A → ro_less Q e o A Y)
    (pz : ro_positive Q e o Z)
    (hit : ∀ m, ro_positive Q e o m → ShellAccuracy Q e o q R S Z m) :
    ¬ ro_less Q e o Y Z := by
  rintro ⟨d,pd,yd⟩
  obtain ⟨m,pm,dm,_⟩ := thermal_divide w pd pz
  obtain ⟨N,cn,test⟩ := hit m pm
  have total := (an_group w).reversible.toProbeSum.total
  obtain ⟨n,ne⟩ := total N e
  have c := rc_succ cn ne
  obtain ⟨A,sum⟩ := sums n c
  obtain ⟨u,pu,au⟩ := bound n A c sum
  obtain ⟨H,ud⟩ := total u d
  have ah := az_rotate w au ud yd
  have md := aq_comm w dm (am_star_axis w (ro_self w pm.1))
  obtain ⟨b,mb,_⟩ := am_total w (ad_axis w md) H
  have lt := test n c (roc_next w ne) A H b sum ah mb
  exact ro_reverse w lt ((ro_dilate w pm md mb).mp ⟨u,pu,an_swap w ud⟩)

/-- For scalar tolerances, any candidate upper value agreeing at
    every precision has the same row. This is independent of how
    the candidate was obtained. -/
theorem thermal_limit_unique (w : rw_marked Q e o f M D P)
    (sums : ∀ n, rc_count Q e o n → ∃ A, ShellSum Q e o q R S n A)
    (py : ro_positive Q e o Y)
    (by' : ∀ n A, rc_count Q e o n → ShellSum Q e o q R S n A → ro_less Q e o A Y)
    (hy : ∀ m, ro_positive Q e o m → ShellAccuracy Q e o q R S Y m)
    (pz : ro_positive Q e o Z)
    (bz : ∀ n A, rc_count Q e o n → ShellSum Q e o q R S n A → ro_less Q e o A Z)
    (hz : ∀ m, ro_positive Q e o m → ShellAccuracy Q e o q R S Z m) : SameRow Q Y Z := by
  rcases ro_total w (ro_self w py.1) (ro_self w pz.1) with eq|lt|gt
  · exact eq
  · exact False.elim (thermal_no_larger w sums by' pz hz lt)
  exact False.elim (thermal_no_larger w sums bz py hy gt)

#print axioms thermal_first_powers
#print axioms thermal_no_larger
#print axioms thermal_limit_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
