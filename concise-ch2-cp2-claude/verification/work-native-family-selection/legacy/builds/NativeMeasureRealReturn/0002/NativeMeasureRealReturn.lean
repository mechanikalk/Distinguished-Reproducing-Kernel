import NativeMeasureReal
import NativeRealObstruction
import Concise.FourFamilySelection

/-! The contradiction is the native polynomial sampling obstruction.
The original measure proposal is used to extract the integral identities.
The degree and the number of coordinates are independent here. -/
noncomputable section
namespace Concise.NativeMeasure
open MeasureTheory
open Drk.FPL.RealHomogeneousPowerObstruction (ambientKernel)
open Drk.FPL.RealHomogeneousPowerReturn (proposal)
open FourFamilySelection (Reproduces)
variable {ι Ω State : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]

omit [Fintype ι] [DecidableEq ι] in
theorem no_power_tests (p : ℕ) (hp : 2≤p) (μ : Measure Ω) (label : Ω → ι → ℝ) (i j : ι) :
    ¬ PowerTests p μ label i j :=
  NativeRealObstruction.no_power (sampling μ) p hp
    (fun x => ofReal (label x i)) (fun x => ofReal (label x j))

theorem real_ambient_no_reproduction (p : ℕ) (hp : 2≤p)
    (μ : Measure Ω) (label : Ω → ι → ℝ) (i j : ι) (hij : i≠j) :
    ¬ Reproduces (ambientKernel p) (fun a b => a*b) μ label := by
  intro h
  exact no_power_tests p hp μ label i j (power_tests p μ label i j hij
    (fun x y => (h x y).1) (fun x y => (h x y).2))

theorem real_ambient_admitted_empty (p : ℕ) (hp : 2≤p) (i j : ι) (hij : i≠j)
    (μ : Measure Ω) (label : Ω → ι → ℝ)
    (kernelIn : State → (ι → ℝ) → (ι → ℝ) → ℝ)
    (extra : State → Prop) (next : State → State)
    (D : (proposal p i μ label kernelIn extra next).AdmittedDomain) :
    ∀ s, ¬ D.admitted s :=
  fun _ hs => no_power_tests p hp μ label i j
    (power_tests_of_admitted p i j hij μ label kernelIn extra next D hs)

theorem real_no_reproduction (n : ℕ) (hn : 1≤n) (μ : Measure Ω)
    (label : Ω → Fin (n+1) → ℝ) :
    ¬ Reproduces (ambientKernel (n+1)) (fun a b => a*b) μ label :=
  real_ambient_no_reproduction (n+1) (by omega) μ label 0 ⟨1,by omega⟩ (by simp)

theorem real_admitted_empty (n : ℕ) (hn : 1≤n) (μ : Measure Ω)
    (label : Ω → Fin (n+1) → ℝ)
    (kernelIn : State → (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) → ℝ)
    (extra : State → Prop) (next : State → State)
    (D : (proposal (n+1) (0 : Fin (n+1)) μ label kernelIn extra next).AdmittedDomain) :
    ∀ s, ¬ D.admitted s :=
  real_ambient_admitted_empty (n+1) (by omega) (0 : Fin (n+1)) ⟨1,by omega⟩ (by simp)
    μ label kernelIn extra next D

end Concise.NativeMeasure
