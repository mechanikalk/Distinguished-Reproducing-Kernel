import Drk.Papers.DistinguishedReproducingKernel.CarriedKernelConvolution
import Mathlib.MeasureTheory.Measure.Count

noncomputable section
open MeasureTheory Drk.DRK.CarriedKernelConvolution

#print axioms carriage
#print axioms actual_output
#print axioms undefined_of_not_integrable
#print axioms integrable_of_wellDefined
#print axioms reproduction_of_transition
#print axioms reproduction_of_branch

private def constantKernel : Unit → Unit → ℝ := fun _ _ => 1

private theorem constant_nonzero : constantKernel ≠ 0 := by
  intro h
  have he := congrFun (congrFun h ()) ()
  norm_num [constantKernel] at he

-- A positive control: the same kernel reproduces while the WHOLE state changes.
private def constantProposal := proposal constantKernel constant_nonzero
  (Measure.dirac ()) (fun _ : Unit => ()) (fun a b => a * b)
  (fun _ : Bool => constantKernel) (fun _ => True) Bool.not

private theorem constant_output (s : Bool) :
    constantProposal.action s = some (constantKernel, !s) := by
  simp [constantProposal, proposal, IntegrableKernel, constantKernel]
  funext x y
  simp [convolution, constantKernel]

private def constantDomain : constantProposal.AdmittedDomain where
  admitted := fun _ => True
  wellDefined := fun {s} _ => ⟨_, constant_output s⟩
  carries := fun _ => ⟨rfl, trivial⟩
  prior := fun {s} _ => ⟨!s, trivial, by simpa using constant_output (!s)⟩

private theorem constantBranch : constantDomain.ReproductiveBranch where
  nonempty := ⟨false, trivial⟩
  continues := fun {s} _ => ⟨!s, trivial, constant_output s, trivial⟩

#print axioms constantBranch

-- Totalized integration of a divergent constant is NOT a realized output.
example :
    (proposal constantKernel constant_nonzero (Measure.count : Measure ℕ)
      (fun _ => ()) (fun a b => a * b) (fun _ : Unit => constantKernel)
      (fun _ => True) id).action () = none := by
  apply undefined_of_not_integrable
  intro hi
  have hconst : Integrable (fun _ : ℕ => (1 : ℝ)) Measure.count := by
    simpa [constantKernel] using hi () ()
  have hfinite : IsFiniteMeasure (Measure.count : Measure ℕ) :=
    (integrable_const_iff_isFiniteMeasure (by norm_num : (1 : ℝ) ≠ 0)).mp hconst
  have hne := @measure_ne_top ℕ _ Measure.count hfinite Set.univ
  exact hne (Measure.count_apply_infinite Set.infinite_univ)

-- Zero measure makes a well-defined zero output, not exact nonzero return.
example (s : Bool) :
    (proposal constantKernel constant_nonzero (0 : Measure Unit)
      (fun _ => ()) (fun a b => a * b) (fun _ : Bool => constantKernel)
      (fun _ => True) Bool.not).action s = some (0, !s) := by
  simp [proposal, IntegrableKernel]
  funext x y
  simp [convolution]
