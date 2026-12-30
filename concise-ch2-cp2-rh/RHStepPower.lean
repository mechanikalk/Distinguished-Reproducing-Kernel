import RHStepDensity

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


/-- One calibrated cell determines the power index on rows. Test a
    candidate power against the normalized weight and the actual metric
    determinant. Neither independent names nor distinct-axis pinning
    are needed. The last equivalence tests an index of the form n+1. -/
theorem step_power (w : rw_marked Q e o f M D P) :
    ∃ b c m μ, IntrinsicSum Q e e b ∧ IntrinsicSum Q b e c ∧
      PlaneDet Q e o f (ChartMetric Q e o true e e) m ∧
      PlaneDet Q e o f (FirstResponse Q e o true e e) m ∧
      ro_positive Q e o m ∧ am_mul Q e o m m μ ∧
      (∀ k, (∃ a, WeightAt Q e o (fun i j => hs_pair Q e o true e i e j) k e e a ∧
        am_mul Q e o a μ m) ↔ SameRow Q k c) ∧
      ∀ n k, IntrinsicSum Q n e k →
        ((∃ a, WeightAt Q e o (fun i j => hs_pair Q e o true e i e j) k e e a ∧
        am_mul Q e o a μ m) ↔ SameRow Q n b) := by
  obtain ⟨b,two⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨c,three⟩ := (an_group w).reversible.toProbeSum.total b e
  obtain ⟨k',l'⟩ := area_agreement w
  obtain ⟨a,m,μ,ka,_,det,first,pm,_,mm,weight,_⟩ := (step_density w k' l' e).1
  have base : hs_pair Q e o true e e e e b :=
    (hs_affine w).mpr ⟨e,e,ap_scalar w am_unit,am_refl,two⟩
  have bc := (column_power w two three base).mp ka
  have em := ad_axis w mm
  have eμ := am_closed w mm em
  have live : ¬ SameRow Q μ o :=
    fun z => pm.2 ((am_zero w weight).mpr (.inr z))
  have test : ∀ k, (∃ a, WeightAt Q e o (fun i j => hs_pair Q e o true e i e j) k e e a ∧
        am_mul Q e o a μ m) ↔ SameRow Q k c := by
    intro k
    constructor
    · rintro ⟨u,⟨d,h,p⟩,um⟩
      have bk := rpow_base w p (hs_unique w h base)
      have same := (am_cancel w live (aq_comm w um eμ) (aq_comm w weight eμ)).mpr am_refl
      exact (rpow_faithful w two bk bc).mp same
    intro kc
    exact ⟨a,⟨b,base,rpow_move w bc am_refl (am_rev kc) am_refl⟩,weight⟩
  refine ⟨b,c,m,μ,two,three,det,first,pm,mm,test,?_⟩
  intro n k nk
  apply (test k).trans
  exact ⟨(an_group w).cancel (an_swap w nk) (an_swap w three),
    fun nb => (an_group w).single ((ag_rows w nb am_refl am_refl).mp nk) three⟩

#print axioms step_power
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
