import Drk.Papers.DistinguishedReproducingKernel.ProducedResponse
import Drk.Papers.NoFreeParameters.ResponseGap
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Check actual pair/state response equality and recurrence. The examples
test the theorems' scope; neither is asserted to be an intrinsic DRK model. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Topology Drk Drk.DRK Drk.DRK.WholeStateResponse
open Drk.DRK.RecursiveResponse Drk.DRK.ProducedResponse

-- The surviving complex direction is accounted for at every return, with
-- renewed admission, without any cyclicity or future-detection premise.
example (n : ℕ) :
    (0, transport FPL.ResponseGap.proposal (n + 1) FPL.ResponseGap.u
      FPL.ResponseGap.extra) ∈
        responseSet FPL.ResponseGap.proposal FPL.ResponseGap.domain
          (realizedPair FPL.ResponseGap.proposal)
          (orbit FPL.ResponseGap.proposal n FPL.ResponseGap.u) ∧
    AdmittedVariation FPL.ResponseGap.proposal FPL.ResponseGap.domain
      (orbit FPL.ResponseGap.proposal (n + 1) FPL.ResponseGap.u)
      (transport FPL.ResponseGap.proposal (n + 1) FPL.ResponseGap.u
        FPL.ResponseGap.extra) := by
  exact recursive_pair_response_mem _ _ FPL.ResponseGap.branch
    (fun s _ => (FPL.ResponseGap.actual_derivative s).differentiableAt)
    (FPL.ResponseGap.all_variations _) n

-- Direct identity with the actual recursive response, with differentiability
-- and metric preservation proved for the same example action.
example (n : ℕ) :
    transport FPL.ResponseGap.proposal (n + 1) FPL.ResponseGap.u
      FPL.ResponseGap.u ≠ 0 := by
  exact readout_nonzero_of_recursive_response _ _ FPL.ResponseGap.branch
    (fun s _ => (FPL.ResponseGap.actual_derivative s).differentiableAt)
    (fun s _ => Eventually.of_forall (fun x => FPL.ResponseGap.actual_metric x s))
    (FPL.ResponseGap.all_variations _) FPL.ResponseGap.u_ne_zero n
    _ id rfl rfl

-- Even a non-injective recovery is allowed: only recovery of this one
-- transported response matters. A zero readout cannot fulfill that identity.
example {V : Type*} [Zero V] (recover : V → FPL.ResponseGap.H)
    (recover_zero : recover 0 = 0) (n : ℕ) :
    recover 0 ≠ transport FPL.ResponseGap.proposal (n + 1)
      FPL.ResponseGap.u FPL.ResponseGap.u := by
  intro hidentify
  exact readout_nonzero_of_recursive_response _ _ FPL.ResponseGap.branch
    (fun s _ => (FPL.ResponseGap.actual_derivative s).differentiableAt)
    (fun s _ => Eventually.of_forall (fun x => FPL.ResponseGap.actual_metric x s))
    (FPL.ResponseGap.all_variations _) FPL.ResponseGap.u_ne_zero n
    (0 : V) recover recover_zero hidentify rfl

-- A nonzero real normalization can be recovered before applying the bridge;
-- it does not become an independent primitive-nonvanishing premise.
example (n : ℕ) (a : ℝ) (ha : a ≠ 0) :
    a • transport FPL.ResponseGap.proposal (n + 1) FPL.ResponseGap.u
      FPL.ResponseGap.u ≠ 0 := by
  apply readout_nonzero_of_recursive_response _ _ FPL.ResponseGap.branch
    (fun s _ => (FPL.ResponseGap.actual_derivative s).differentiableAt)
    (fun s _ => Eventually.of_forall (fun x => FPL.ResponseGap.actual_metric x s))
    (FPL.ResponseGap.all_variations _) FPL.ResponseGap.u_ne_zero n
    _ (fun w => a⁻¹ • w) (smul_zero _)
  simp only [smul_smul, inv_mul_cancel₀ ha, one_smul]

-- An admitted domain need not be open in its ambient chart. The kernel return
-- here has a nonzero transverse derivative, but zero variation along admission.
private def P : ClosureProposal ℝ (ℝ × ℝ) where
  kernel := 1
  kernel_ne_zero := one_ne_zero
  properlyCarries := fun _ s => s.1 ≠ 0
  action := fun s => some (1 + s.2, (-s.1, s.2))

private def D : P.AdmittedDomain where
  admitted := fun s => s.1 ≠ 0 ∧ s.2 = 0
  wellDefined := fun _ => ⟨_, rfl⟩
  carries := fun h => h.1
  prior := by
    intro s hs
    refine ⟨(-s.1, s.2), ⟨neg_ne_zero.mpr hs.1, hs.2⟩, ?_⟩
    change P.action (-s.1, s.2) = some (P.kernel, s)
    simpa [P, hs.2] using (Prod.ext rfl hs.2.symm : (s.1, 0) = s)

private theorem B : D.ReproductiveBranch := by
  refine ⟨⟨(1, 0), by simp [D]⟩, ?_⟩
  intro s hs
  refine ⟨(-s.1, s.2), hs, ?_, neg_ne_zero.mpr hs.1, hs.2⟩
  change P.action s = some (P.kernel, (-s.1, s.2))
  simp [P, hs.2]

private def γ (t : ℝ) : ℝ × ℝ := (Real.exp t, 0)

private theorem input_derivative : HasDerivAt γ (1, 0) 0 := by
  simpa [γ] using HasDerivAt.prodMk (Real.hasDerivAt_exp (0 : ℝ))
    (hasDerivAt_const (0 : ℝ) (0 : ℝ))

private theorem admitted_curve : ∀ᶠ t in 𝓝 0, D.admitted (γ t) :=
  Eventually.of_forall (fun t => ⟨Real.exp_ne_zero t, rfl⟩)

private theorem state_derivative :
    HasDerivAt (fun t => P.successor (γ t)) (-1, 0) 0 := by
  simpa [Drk.DRK.ClosureProposal.successor, P, γ] using
    HasDerivAt.prodMk (Real.hasDerivAt_exp (0 : ℝ)).neg
      (hasDerivAt_const (0 : ℝ) (0 : ℝ))

example : HasDerivAt (fun t => realizedPair P (γ t)) (0, (-1, 0)) 0 :=
  (pair_hasDerivAt_iff P D B admitted_curve).mpr ⟨rfl, state_derivative⟩

example : AdmittedVariation P D (-1, 0) (-1, 0) := by
  have hw : (-1, 0) ∈ responseSet P D (P.successor) (1, 0) :=
    ⟨γ, (1, 0), by simp [γ], input_derivative, admitted_curve, state_derivative⟩
  exact produced_response_admitted P D B hw

-- A nonzero kernel component cannot be hidden in the state response set.
example : ((1 : ℝ), (-1, 0)) ∉ responseSet P D (realizedPair P) (1, 0) := by
  rw [pair_responseSet_eq P D B]
  rintro ⟨w, _, h⟩
  have hfirst := congrArg Prod.fst h
  norm_num at hfirst

#print axioms realized_pair_of_admitted
#print axioms pair_hasDerivAt_iff
#print axioms pair_responseSet_eq
#print axioms produced_response_admitted
#print axioms recursive_pair_response
#print axioms recursive_pair_response_mem
#print axioms readout_nonzero_of_recursive_response
