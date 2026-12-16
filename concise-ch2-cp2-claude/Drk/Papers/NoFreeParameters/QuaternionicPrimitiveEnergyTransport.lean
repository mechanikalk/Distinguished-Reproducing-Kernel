import Drk.Papers.NoFreeParameters.QuaternionicGeneratorContraction

/-!
The actual quaternionic boundary bracket supplies a nonzero contraction for
every nonzero selected vertical covector. Its energy and covariance can both
be calculated, but covariance transports the covector as well as its vector.
It does not preserve the nullspace of one selected scalar readout.

The finite unit-J calculation below preserves the real boundary metric and
bracket while moving the right-i contraction out of its real line. This is
a calculation of the proposed local supplier, not a full DRK counterexample.
-/

noncomputable section
namespace Drk.FPL.QuaternionicPrimitiveEnergyTransport

open Quaternion QuaternionicBoundaryObstruction QuaternionicGeneratorContraction
open scoped BigOperators

local notation "ℍ" => Quaternion ℝ

/-- Pair the candidate's actual vertical bracket with a selected real covector. -/
-- Review role: SUPPORT | QuaternionicPrimitiveEnergyTransport.scalarReadout
def scalarReadout (z : Vertical) : Vertical →ₗ[ℝ] ℝ where
  toFun v := ∑ a, z a * v a
  map_add' v w := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring

/-- The right pure-imaginary generator is the metric operator of this covector. -/
-- Review role: MAIN | QuaternionicPrimitiveEnergyTransport.bracket_operator_pairing
theorem bracket_operator_pairing (z : Vertical) (x y : ℍ) :
    horizontalGram (fun _ : Fin 1 => right (pure z) x) (fun _ => y) =
      scalarReadout z (beta x y) := by
  simp [horizontalGram, right, QuaternionicBoundaryObstruction.pure,
    scalarReadout, beta_apply, imaginary,
    Fin.sum_univ_three, Matrix.cons_val_two]
  ring

/-- The scalar energy is positive for every nonzero selected covector. -/
-- Review role: MAIN | QuaternionicPrimitiveEnergyTransport.contraction_energy
theorem contraction_energy (z : Vertical) :
    scalarReadout z (contraction (right (pure z))) =
      4 * ∑ a : Fin 3, (z a) ^ 2 := by
  rw [contraction_right, imaginary_pure]
  simp only [scalarReadout, LinearMap.coe_mk, AddHom.coe_mk,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

-- Review role: BRIDGE | QuaternionicPrimitiveEnergyTransport.contraction_energy_pos
theorem contraction_energy_pos {z : Vertical} (hz : z ≠ 0) :
    0 < scalarReadout z (contraction (right (pure z))) := by
  obtain ⟨a, ha⟩ : ∃ a, z a ≠ 0 := by
    by_contra! h
    exact hz (funext h)
  rw [contraction_energy]
  have hsum : 0 < ∑ a, (z a) ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_ne_zero ha)
      (Finset.single_le_sum (fun b _ => sq_nonneg (z b)) (Finset.mem_univ a))
  positivity

-- Review role: BRIDGE | QuaternionicPrimitiveEnergyTransport.contraction_nonzero
theorem contraction_nonzero {z : Vertical} (hz : z ≠ 0) :
    contraction (right (pure z)) ≠ 0 := by
  intro h
  have hp := contraction_energy_pos hz
  rw [h, map_zero] at hp
  exact (lt_irrefl 0) hp

/-- Exact return of a nonconstant kernel by the SAME right-pure generator
forces its covector to be nonzero and therefore its calculated contraction
`4 • z` to survive. Nonvanishing is derived from the return equation, not
supplied as a separate primitive-response hypothesis. -/
-- Review role: MAIN | QuaternionicPrimitiveEnergyTransport.contraction_nonzero_of_kernel_return
theorem contraction_nonzero_of_kernel_return {KernelValue : Type*}
    (z : Vertical) (K : ℍ → ℍ → KernelValue)
    (hK : ∃ x y, K x y ≠ K 0 0)
    (hreturn : ∀ x y, K (right (pure z) x) (right (pure z) y) = K x y) :
    contraction (right (pure z)) ≠ 0 := by
  apply contraction_nonzero
  intro hz
  obtain ⟨x, y, hxy⟩ := hK
  exact hxy (by simpa only [hz, map_zero, right, LinearMap.coe_mk,
    AddHom.coe_mk, mul_zero] using (hreturn x y).symm)

/-- Both arguments of the scalar pairing transport; the chosen covector need
not be fixed. -/
-- Review role: MAIN | QuaternionicPrimitiveEnergyTransport.scalarReadout_transport
theorem scalarReadout_transport (q : ℍ) (hq : normSq q = 1)
    (z v : Vertical) :
    scalarReadout (verticalAction q hq z) (verticalAction q hq v) =
      scalarReadout z v := by
  have hv : beta 1 (pure v) = v := by
    simp [beta_apply]
  rw [← hv, ← spatial_bracket q hq, ← bracket_operator_pairing,
    pure_verticalAction, right_intertwines q hq, spatial_gram q hq,
    bracket_operator_pairing]

/-- The calculated nonzero i-contraction is transported to minus the k-contraction. -/
-- Review role: DIAGNOSTIC | QuaternionicPrimitiveEnergyTransport.unitJ_contraction
theorem unitJ_contraction :
    verticalAction unitJ unitJ_normSq (contraction (right iUnit)) = ![0, 0, -4] := by
  rw [unit_i_contractions.2, unitJ_verticalAction]
  funext a
  fin_cases a <;>
    norm_num [VerticalRotationObstruction.rotation_apply, Fin.ext_iff,
      Matrix.cons_val_two]

/-- Allowing a sign on the original line does not absorb this transport. -/
-- Review role: DIAGNOSTIC | QuaternionicPrimitiveEnergyTransport.unitJ_contraction_not_in_line
theorem unitJ_contraction_not_in_line :
    verticalAction unitJ unitJ_normSq (contraction (right iUnit)) ∉
      Submodule.span ℝ {contraction (right iUnit)} := by
  rw [unitJ_contraction, unit_i_contractions.2]
  intro h
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
  have heq := congrFun hc 2
  norm_num [Matrix.cons_val_two] at heq

/-- The same genuine boundary rotation fails to preserve the nullspace of
the selected i-covector. Real metric and bracket covariance alone are weaker. -/
-- Review role: DIAGNOSTIC | QuaternionicPrimitiveEnergyTransport.unitJ_scalar_nullspace_moves
theorem unitJ_scalar_nullspace_moves :
    scalarReadout ![1, 0, 0] ![0, 0, 1] = 0 ∧
      scalarReadout ![1, 0, 0]
        (verticalAction unitJ unitJ_normSq ![0, 0, 1]) = 1 := by
  rw [unitJ_verticalAction]
  norm_num [scalarReadout, Fin.sum_univ_three,
    VerticalRotationObstruction.rotation_apply, Matrix.cons_val_two, Fin.ext_iff]

/-- Scalarizing the bracket at the fixed real radial point. -/
-- Review role: SUPPORT | QuaternionicPrimitiveEnergyTransport.radialJet
def radialJet (z : Vertical) : ℍ →ₗ[ℝ] ℝ :=
  (scalarReadout z).comp (beta 1)

-- Review role: BRIDGE | QuaternionicPrimitiveEnergyTransport.radialJet_eq
theorem radialJet_eq (z : Vertical) (x : ℍ) :
    radialJet z x = scalarReadout z (imaginary x) := by
  simp [radialJet, beta_apply]

/-- Conjugation preserves the radial point and transports the selected
scalar jet, rather than fixing every possible scalarization. -/
-- Review role: MAIN | QuaternionicPrimitiveEnergyTransport.radialJet_transport
theorem radialJet_transport (q : ℍ) (hq : normSq q = 1)
    (z : Vertical) (x : ℍ) :
    radialJet (verticalAction q hq z) (conjugation q x) = radialJet z x := by
  rw [radialJet_eq, radialJet_eq, ← verticalAction_imaginary q hq x]
  exact scalarReadout_transport q hq z (imaginary x)

/-- Even fixing the real radial point does not preserve the selected
scalar-jet nullspace: the geometric symmetry also transports its covector. -/
-- Review role: DIAGNOSTIC | QuaternionicPrimitiveEnergyTransport.radialJet_nullspace_moves
theorem radialJet_nullspace_moves :
    conjugation unitJ (1 : ℍ) = 1 ∧
      radialJet ![1, 0, 0] kUnit = 0 ∧
      radialJet ![1, 0, 0] (conjugation unitJ kUnit) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using conjugation_fixes_real unitJ unitJ_normSq 1
  · rw [radialJet_eq]
    exact unitJ_scalar_nullspace_moves.1
  · rw [radialJet_eq, ← verticalAction_imaginary unitJ unitJ_normSq]
    exact unitJ_scalar_nullspace_moves.2

end Drk.FPL.QuaternionicPrimitiveEnergyTransport
