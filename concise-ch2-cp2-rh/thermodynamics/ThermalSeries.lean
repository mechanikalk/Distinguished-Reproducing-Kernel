import ThermalRemainder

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

/-- At zero the two diagonal powers agree. From the first positive
    count on, the shell term is strictly positive. -/
theorem thermal_term_sign (w : rw_marked Q e o f M D P)
    (ps : ro_positive Q e o S) (sr : ro_less Q e o S R)
    (rn : rpow_at Q e o R n r) (sn : rpow_at Q e o S n s)
    (sw : IntrinsicSum Q s W r) :
    ro_real_square Q e o W ∧ (¬ SameRow Q n o → ro_positive Q e o W) := by
  have live : ¬ SameRow Q n o → ro_positive Q e o W := by
    intro nz
    obtain ⟨v,pv,sv⟩ := thermal_power_lt w ps sr sn rn nz
    exact ro_pos_transfer w pv ((an_group w).cancel sv sw am_refl)
  refine ⟨?_,live⟩
  rcases ro_cases w n with no|nz
  · have se := (rpow_zero_iff w sn.1 no).mp sn
    have re := (rpow_zero_iff w rn.1 no).mp rn
    have so : IntrinsicSum Q s o r := (rc_add_zero w am_refl).mpr (am_trans se (am_rev re))
    have ow := (an_group w).cancel so sw am_refl
    exact ⟨o,am_star_zero,am_move w am_zero_left am_refl am_refl ow⟩
  exact (live nz).1

theorem thermal_sum_sign (w : rw_marked Q e o f M D P)
    (pq : ro_positive Q e o q) (ps : ro_positive Q e o S) (sr : ro_less Q e o S R)
    (sum : ShellSum Q e o q R S n A) : ro_real_square Q e o A := by
  refine sum (fun _ u => ro_real_square Q e o u) ?_ ?_
  · exact fun _ _ _ uo => ⟨o,am_star_zero,am_move w am_zero_left am_refl am_refl (am_rev uo)⟩
  intro _ _ _ _ _ _ _ _ nu _ rn sn sw qp up
  exact ro_add w nu (ro_product w pq.1 (thermal_term_sign w ps sr rn sn sw).1 qp) up

theorem thermal_gap_sign (w : rw_marked Q e o f M D P)
    (pr : ro_positive Q e o R) (ps : ro_positive Q e o S) (sr : ro_less Q e o S R)
    (pb : ro_positive Q e o B) (pz : ro_positive Q e o Z)
    (gap : ShellGap Q e o R S B Z n H) : ro_positive Q e o H := by
  obtain ⟨r,s,W,z,u,rn,sn,sw,rz,wb,zu⟩ := gap
  have nu := ro_product w (thermal_term_sign w ps sr rn sn sw).1 pb.1 wb
  exact ro_rise w nu (ro_times w (rpow_positive w pr rn) pz rz) (an_swap w zu)

/-- All terms are realized in the selected tables. All finite sums
    exist. A positive balance gives an exact positive remainder and
    fixes the row of the sum at each count. -/
theorem thermal_series (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    ∀ a b x y q R S V, ¬ SameRow Q a o → ¬ SameRow Q b o → ¬ SameRow Q x o →
      WeightedStep Q e o K L a b x y q R S V →
      (∀ n r s W, rpow_at Q e o R n r → rpow_at Q e o S n s → IntrinsicSum Q s W r →
        ro_real_square Q e o W ∧ (¬ SameRow Q n o → ro_positive Q e o W) ∧
        ∃ d z E J u A B C, K y y d ∧ K z z E ∧ rpow_at Q e o d n E ∧
          ResponseShell Q e o L E J ∧ Amplitude Q e o K z o u ∧
          rpow_at Q e o W b A ∧ rpow_at Q e o J b B ∧ rpow_at Q e o u a C ∧
          am_mul Q e o B C A) ∧
      ∀ n, rc_count Q e o n → (∃ A, ShellSum Q e o q R S n A) ∧
        ∀ A, ShellSum Q e o q R S n A → ro_real_square Q e o A ∧
          ∀ B Z, ro_positive Q e o B → ro_positive Q e o Z → StepBalance Q e o q R S V B Z →
            (∃ H, ShellGap Q e o R S B Z n H ∧ ro_positive Q e o H ∧ IntrinsicSum Q A H Z) ∧
            ro_less Q e o A Z ∧ ∀ U, ShellSum Q e o q R S n U → SameRow Q U A := by
  intro a b x y q R S V na nb nx step
  obtain ⟨pq,ps,pv,sv,_⟩ := thermal_factors w k' l' na nb nx step
  have pr := ro_rise w ps.1 pv sv
  have sr : ro_less Q e o S R := ⟨V,pv,sv⟩
  have rr := am_star_axis w (ro_self w pr.1)
  have rs := am_star_axis w (ro_self w ps.1)
  constructor
  · intro n r s W rn sn sw
    have sign := thermal_term_sign w ps sr rn sn sw
    exact ⟨sign.1,sign.2,thermal_summand w k' l' step rn sn sw⟩
  intro n cn
  refine ⟨thermal_sum_exists w (am_star_axis w (ro_self w pq.1)) rr rs cn,?_⟩
  intro A sum
  refine ⟨thermal_sum_sign w pq ps sr sum,?_⟩
  intro B Z pb pz bal
  obtain ⟨H,gap,ah⟩ := thermal_telescopes w rr rs sv bal sum
  have ph := thermal_gap_sign w pr ps sr pb pz gap
  refine ⟨⟨H,gap,ph,ah⟩,⟨H,ph,ah⟩,?_⟩
  intro U sum'
  obtain ⟨G,other,ug⟩ := thermal_telescopes w rr rs sv bal sum'
  have uh := (ag_rows w am_refl (thermal_gap_unique w other gap) am_refl).mp ug
  exact (an_group w).cancel (an_swap w uh) (an_swap w ah) am_refl

#print axioms thermal_term_sign
#print axioms thermal_sum_sign
#print axioms thermal_gap_sign
#print axioms thermal_series
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
