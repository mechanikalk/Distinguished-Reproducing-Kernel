import Drk.Papers.NoFreeParameters.ActualStateTopology
import Drk.Papers.NoFreeParameters.IntrinsicPhaseSuccessor

/-!
Continuity of the actual phase variation in the topology of all carried
state fields. Both the input state and its phase parameter may vary. The
internal kernel, anchor, and every indexed section are retained unchanged
by each individual phase variation; their convergent variations remain part
of the same whole-state limit.

These statements concern the explicitly defined phaseCurve and the scoped
ActualStateTopology. They do not identify a candidate symmetry or a different
presentation sequence with this phase variation. Limit uniqueness applies
only after the SAME phaseCurve sequence has been identified.
-/

noncomputable section
namespace Drk.FPL.ActualPhaseInputContinuity

open Filter Topology GlobalReturnSuccessor IntrinsicPhaseSuccessor ActualStateTopology
open scoped ActualStateTopology

variable {compact : Bool} {Index : Type*}

/-- The actual full-input phase variation is jointly continuous in its state
and real parameter. No admission or spatial-derivative continuity is needed. -/
-- Review role: MAIN | ActualPhaseInputContinuity.continuous_phaseCurve
theorem continuous_phaseCurve :
    Continuous (fun st : State compact Index × ℝ =>
      phaseCurve compact Index st.1 st.2) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun st : State compact Index × ℝ =>
    (st.1.kernelIn, Complex.exp ((st.2 : ℂ) * Complex.I) * st.1.phase,
      st.1.direction, st.1.content))
  exact (continuous_kernelIn.comp continuous_fst).prodMk
    (((Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).mul
        (continuous_phase.comp continuous_fst)).prodMk
      ((continuous_direction.comp continuous_fst).prodMk
        (continuous_content.comp continuous_fst)))

/-- Convergent whole states and convergent phase parameters give the phase
variation of their limits, retaining every other carried field. -/
-- Review role: MAIN | ActualPhaseInputContinuity.phaseCurve_tendsto
theorem phaseCurve_tendsto {I : Type*} {l : Filter I}
    {states : I → State compact Index} {times : I → ℝ}
    {s : State compact Index} {t : ℝ}
    (hs : Tendsto states l (𝓝 s)) (ht : Tendsto times l (𝓝 t)) :
    Tendsto (fun j => phaseCurve compact Index (states j) (times j))
      l (𝓝 (phaseCurve compact Index s t)) := by
  exact (continuous_phaseCurve.tendsto (s, t)).comp (hs.prodMk_nhds ht)

/-- A second whole-state limit of this identical phaseCurve sequence is the
calculated phase variation. No comparison with another input action is inferred. -/
-- Review role: MAIN | ActualPhaseInputContinuity.phaseCurve_limit_unique
theorem phaseCurve_limit_unique {I : Type*} {l : Filter I} [NeBot l]
    {states : I → State compact Index} {times : I → ℝ}
    {s y : State compact Index} {t : ℝ}
    (hs : Tendsto states l (𝓝 s)) (ht : Tendsto times l (𝓝 t))
    (hy : Tendsto (fun j => phaseCurve compact Index (states j) (times j)) l (𝓝 y)) :
    y = phaseCurve compact Index s t :=
  tendsto_nhds_unique hy (phaseCurve_tendsto hs ht)

end Drk.FPL.ActualPhaseInputContinuity
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
