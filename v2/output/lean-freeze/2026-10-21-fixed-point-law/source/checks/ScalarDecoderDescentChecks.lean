import Drk.Papers.NoFreeParameters.ScalarDecoderDescent
import Drk.Papers.NoFreeParameters.QuaternionicProducedLineTransport

noncomputable section
open Drk.FPL ScalarDecoderDescent

private def first : (ℂ × ℂ) →ₗ[ℝ] ℂ := LinearMap.fst ℝ ℂ ℂ

-- Two decoded quarter-phase values supply scalar coverage, while the
-- full vector carrier is larger than the scalar plane.
example : Function.Surjective first := by
  exact surjective_of_quarter_phase first (1, 0) (Complex.I, 0) one_ne_zero (by simp [first])

private def scaling : ℂ →* Module.End ℝ (ℂ × ℂ) where
  toFun z :=
    { toFun := fun v => (z * v.1, v.2)
      map_add' := by intro v w; ext <;> simp [mul_add]
      map_smul' := by
        intro r v
        ext <;> simp [Complex.real_smul, mul_comm, mul_left_comm] }
  map_one' := by ext v <;> simp
  map_mul' := by intro z w; ext v <;> simp [mul_assoc]

-- Fiber-preserving full transport supplies an honest scalar representation.
-- This tests the algebraic bridge, not a full reproductive realization.
example : ∃ rho : ℂ →* Module.End ℝ ℂ,
    ∀ z v, rho z (first v) = first (scaling z v) := by
  apply exists_scalar_representation first (fun z => ⟨(z, 0), rfl⟩) scaling
  intro z v hv
  change z * v.1 = 0
  change v.1 = 0 at hv
  rw [hv, mul_zero]

open Filter Topology Drk.DRK

private def proposal : ClosureProposal ℝ (ℂ × ℂ) where
  kernel := 1
  kernel_ne_zero := one_ne_zero
  properlyCarries := fun _ _ => True
  action := fun x => some (1, x)

private def presentations : Analytic.Presentations (ℂ × ℂ) (ℝ × (ℂ × ℂ)) ℕ where
  presentation := fun _ => Unit
  nonempty := fun _ => ⟨()⟩
  value := fun x _ _ => (1, x)

private theorem realizes : Analytic.Realizes presentations atTop proposal := by
  intro x output
  constructor
  · intro h p
    have he : (1, x) = output := Option.some.inj h
    subst output
    exact tendsto_const_nhds
  · intro h
    have he : (1, x) = output := tendsto_nhds_unique tendsto_const_nhds (h ())
    exact congrArg some he

-- The supplied scalar-fiber equality is calculated at actual stages and
-- transferred through Realizes. This tests only the presentation interface.
example : ∀ z v w, first v = first w →
    first (scaling z v) = first (scaling z w) := by
  apply fibers_preserved_of_realized_stages presentations atTop proposal realizes
    id (fun x => (1, x)) (fun _ => rfl) (fun o => o.2.1)
    (continuous_fst.comp continuous_snd) first (fun _ => rfl) scaling
  intro z v w h
  refine ⟨(), (), Filter.Eventually.of_forall ?_⟩
  intro j
  change z * first v = z * first w
  rw [h]

open QuaternionicProducedLineTransport QuaternionicGeneratorContraction

-- Genuine quaternionic left multiplication need not preserve fibers of
-- the chosen complex scalar projection: equal readouts can separate.
-- This is a carrier diagnostic, not a full DRK counterexample.
example :
    scalarProjection jUnit = scalarProjection (0 : Quaternion ℝ) ∧
      scalarProjection (jUnit * jUnit) ≠ scalarProjection (jUnit * 0) := by
  constructor
  · rfl
  · intro h
    have he := congrArg Complex.re h
    have hz : (0 : Quaternion ℝ).re = 0 := rfl
    norm_num [scalarProjection, jUnit, hz] at he

#print axioms fibers_preserved_iff_kernel
#print axioms fibers_preserved_of_realized_stages
#print axioms exists_scalar_representation
#print axioms scalar_representation_unique
#print axioms surjective_of_quarter_phase
#print axioms no_quaternionic_decoder_descent
#print axioms no_quaternionic_descent_of_realized_stages
#print axioms no_actual_decoder_descent
