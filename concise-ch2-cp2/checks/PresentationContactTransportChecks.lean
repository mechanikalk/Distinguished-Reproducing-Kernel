import Drk.Papers.NoFreeParameters.PresentationContactTransport

noncomputable section
open Filter Topology Drk.DRK Drk.FPL.PresentationContactTransport

/-! Interface regressions only; these simple presentations are not asserted
to satisfy the full geometric reproductive datum. -/

private def constantPresentations : Analytic.Presentations ℝ (ℝ × ℝ) ℕ where
  presentation _ := Unit
  nonempty _ := inferInstance
  value s _ _ := (1, s)

private def constantProposal : ClosureProposal ℝ ℝ where
  kernel := 1
  kernel_ne_zero := one_ne_zero
  properlyCarries _ _ := True
  action s := some (1, s)

private theorem constant_realizes :
    Analytic.Realizes constantPresentations atTop constantProposal := by
  intro s y
  constructor
  · intro h p
    have hy : (1, s) = y := Option.some.inj h
    subst y
    exact tendsto_const_nhds
  · intro h
    have heq : (1, s) = y := tendsto_nhds_unique tendsto_const_nhds (h ())
    exact congrArg some heq

-- Actual allowed finite readouts and their common limits supply the
-- intertwining identity; no whole-output transport is supplied separately.
example : ∀ x : ℝ,
    (LinearEquiv.neg ℝ).toLinearMap ((LinearMap.id : ℝ →ₗ[ℝ] ℝ) x) =
      (LinearMap.id : ℝ →ₗ[ℝ] ℝ) ((LinearEquiv.neg ℝ).toLinearMap x) := by
  apply intertwining_of_realized_readout constantPresentations atTop
    constantProposal constant_realizes (fun x => x) (fun x => (1, x))
    (fun _ => rfl) Prod.snd continuous_snd LinearMap.id (fun _ => rfl)
    (LinearEquiv.neg ℝ).toLinearMap (LinearEquiv.neg ℝ).toLinearMap
  · exact continuous_neg
  · intro x
    exact ⟨(), (), Filter.Eventually.of_forall (fun _ => rfl)⟩

private def axis : ℝ →ₗ[ℝ] (ℝ × ℝ) := LinearMap.id.prod 0

-- Actual inverse transports preserve the represented range, even though
-- that range is strictly smaller than the target carrier.
example (y : ℝ × ℝ) : -y ∈ LinearMap.range axis ↔ y ∈ LinearMap.range axis := by
  exact range_transport_iff axis (LinearEquiv.neg ℝ) (LinearEquiv.neg ℝ)
    (fun x => by simp [axis]) y

example : ¬ Function.Surjective axis := by
  intro h
  obtain ⟨x, hx⟩ := h (0, 1)
  have hy := congrArg Prod.snd hx
  simp [axis] at hy

-- A noninjective contact readout still permits transport to descend through
-- its nullspace when its calculated intertwining identity holds.
example {x : ℝ × ℝ} (hx : x ∈ LinearMap.ker (LinearMap.fst ℝ ℝ ℝ)) :
    -x ∈ LinearMap.ker (LinearMap.fst ℝ ℝ ℝ) := by
  apply kernel_preserved (LinearMap.fst ℝ ℝ ℝ)
    (LinearEquiv.neg ℝ).toLinearMap (LinearEquiv.neg ℝ).toLinearMap
    (fun _ => rfl) hx

#print axioms transport_of_stage_limits
#print axioms intertwining_of_realized_readout
#print axioms kernel_preserved
#print axioms inverse_intertwining
#print axioms range_transport_iff
