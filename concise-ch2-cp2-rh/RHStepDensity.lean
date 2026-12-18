import RHStepFixed
import RHRadialDensity

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}


/-- Normalize the metric determinant by the diagonal, on the same
    table and frame. The compact weight is the square of the metric
    density. The ball weight is one. Both are unique on rows. -/
theorem step_density (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    ∀ x, (∃ a m μ, K x x a ∧ ro_positive Q e o a ∧
      PlaneDet Q e o f (ChartMetric Q e o true x x) m ∧
      PlaneDet Q e o f (FirstResponse Q e o true x x) m ∧
      ro_positive Q e o m ∧ am_mul Q e o a m e ∧
      am_mul Q e o m m μ ∧ am_mul Q e o a μ m ∧
      ∀ v, am_mul Q e o a v m ↔ SameRow Q v μ) ∧
    (rball Q e o x → ∃ b, L x x b ∧ ro_positive Q e o b ∧
      PlaneDet Q e o f (ChartMetric Q e o false x x) b ∧
      PlaneDet Q e o f (FirstResponse Q e o false x x) b ∧
      ∀ v, am_mul Q e o b v b ↔ SameRow Q v e) := by
  intro x
  constructor
  · obtain ⟨axis,_,diag⟩ := compact_entries w k'
    obtain ⟨a,ka,pa⟩ := diag x
    have ea := axis x x a ka
    obtain ⟨m,em,_,_,am,_⟩ := am_inverse w ea pa.2
    have det := (metric_inverse_area w ((determinant_faces w k' l' x x a).1.mp ka)).mpr am
    obtain ⟨μ,mm,_⟩ := am_total w em m
    obtain ⟨t,at',_⟩ := am_total w ea μ
    have tm := am_congr w (am_compose w am mm at') am_one_left am_refl am_refl
    have weight := am_move w at' am_refl am_refl tm
    refine ⟨a,m,μ,ka,pa,det,(response_det w).mpr det,inverse_positive w pa am,am,mm,weight,?_⟩
    intro v
    exact ⟨fun av => (am_cancel w pa.2 av weight).mpr am_refl,
      fun vμ => am_move w weight am_refl (am_rev vμ) am_refl⟩
  intro bx
  obtain ⟨axis,_,diag⟩ := partner_entries w l'
  obtain ⟨b,lb,pb⟩ := diag x bx
  have det := (partner_density w l' bx).mp lb
  have unit := am_one_right w (axis x x b lb)
  exact ⟨b,lb,pb,(response_det w).mp det,det,fun v =>
    ⟨fun bv => (am_cancel w pb.2 bv unit).mpr am_refl,
      fun ve => am_move w unit am_refl (am_rev ve) am_refl⟩⟩

#print axioms step_density
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
