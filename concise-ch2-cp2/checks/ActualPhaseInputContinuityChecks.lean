import Drk.Papers.NoFreeParameters.ActualPhaseInputContinuity

noncomputable section
open Filter Topology Drk.FPL
open GlobalReturnSuccessor IntrinsicPhaseSuccessor ActualStateTopology
open ActualPhaseInputContinuity
open scoped ActualStateTopology

-- Every individual phase variation retains the complete internal kernel,
-- entering anchor, and ALL indexed sections, rather than only a phase readout.
example {compact : Bool} {Index : Type*} (s : State compact Index) (t : ℝ) :
    (phaseCurve compact Index s t).kernelIn = s.kernelIn ∧
      (phaseCurve compact Index s t).direction = s.direction ∧
      (phaseCurve compact Index s t).content = s.content ∧
      (phaseCurve compact Index s t).phase =
        Complex.exp ((t : ℂ) * Complex.I) * s.phase := by
  exact ⟨rfl, rfl, rfl, rfl⟩

-- This test path varies every field, including every retained section.
-- Admission is intentionally unnecessary for continuity of the actual input map.
private def scaledState {compact : Bool} {Index : Type*}
    (s : State compact Index) (x : ℝ) : State compact Index where
  kernelIn := (x : ℂ) • s.kernelIn
  phase := (x : ℂ) * s.phase
  direction := (x : ℂ) • s.direction
  content := fun i => (x : ℂ) • s.content i

private theorem scaledState_continuous {compact : Bool} {Index : Type*}
    (s : State compact Index) : Continuous (scaledState s) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun x : ℝ =>
    ((x : ℂ) • s.kernelIn, (x : ℂ) * s.phase,
      (x : ℂ) • s.direction, fun i => (x : ℂ) • s.content i))
  exact (Complex.continuous_ofReal.smul continuous_const).prodMk
    ((Complex.continuous_ofReal.mul continuous_const).prodMk
      ((Complex.continuous_ofReal.smul continuous_const).prodMk
        (continuous_pi fun _ => Complex.continuous_ofReal.smul continuous_const)))

private theorem scaledState_one {compact : Bool} {Index : Type*}
    (s : State compact Index) : scaledState s 1 = s := by
  cases s
  simp [scaledState]

-- Converging changes to all four fields and an independently varying phase
-- parameter reach the literal phaseCurve of the original whole state.
example {compact : Bool} {Index : Type*} (s : State compact Index)
    (a b : ℕ → ℝ) (t : ℝ)
    (ha : Tendsto a atTop (𝓝 1)) (hb : Tendsto b atTop (𝓝 t)) :
    Tendsto (fun j => phaseCurve compact Index (scaledState s (a j)) (b j))
      atTop (𝓝 (phaseCurve compact Index s t)) := by
  have hs : Tendsto (fun j => scaledState s (a j)) atTop (𝓝 s) := by
    simpa only [Function.comp_def, scaledState_one] using
      ((scaledState_continuous s).tendsto 1).comp ha
  exact phaseCurve_tendsto hs hb

-- The Hausdorff whole-state topology rules out a different second limit
-- when these same varying inputs approach zero phase parameter.
example {compact : Bool} {Index : Type*} (s y : State compact Index)
    (a b : ℕ → ℝ) (ha : Tendsto a atTop (𝓝 1)) (hb : Tendsto b atTop (𝓝 0))
    (hy : Tendsto (fun j => phaseCurve compact Index (scaledState s (a j)) (b j))
      atTop (𝓝 y)) : y = s := by
  have hs : Tendsto (fun j => scaledState s (a j)) atTop (𝓝 s) := by
    simpa only [Function.comp_def, scaledState_one] using
      ((scaledState_continuous s).tendsto 1).comp ha
  simpa only [phase_curve_zero] using phaseCurve_limit_unique hs hb hy

#print axioms continuous_phaseCurve
#print axioms phaseCurve_tendsto
#print axioms phaseCurve_limit_unique
