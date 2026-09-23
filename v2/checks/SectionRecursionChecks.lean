import Drk.Papers.DistinguishedReproducingKernel.SectionRecursion
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
Regression for a proper ambient projection with a lower-dimensional admitted
domain. This exercises the source-formula calculation, including actual
derivatives, without pretending to construct full intrinsic DRK carriage.
-/

noncomputable section
open Filter Topology Drk.DRK Drk.DRK.WholeStateResponse
  Drk.DRK.RecursiveResponse Drk.DRK.SectionRecursion Drk.DRK.ReturnBalance

private def proj : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0

private theorem proj_idempotent (x : ℝ × ℝ) : proj (proj x) = proj x := rfl

private def proposal : ClosureProposal ℝ (ℝ × ℝ) where
  kernel := 1
  kernel_ne_zero := one_ne_zero
  properlyCarries := fun _ _ => True
  action := fun x => some (1, proj x)

private theorem action_formula (x : ℝ × ℝ) :
    proposal.action x = some (proposal.kernel, proj x) := rfl

private def domain : proposal.AdmittedDomain where
  admitted := fun x => x.2 = 0
  wellDefined := fun _ => ⟨_, rfl⟩
  carries := fun _ => trivial
  prior := by
    intro s hs
    refine ⟨s, hs, ?_⟩
    change some (1, (s.1, (0 : ℝ))) = some (1, s)
    rw [← hs]

private theorem branch : domain.ReproductiveBranch := by
  refine ⟨⟨0, rfl⟩, ?_⟩
  intro s hs
  refine ⟨s, hs, ?_, hs⟩
  change some (1, (s.1, (0 : ℝ))) = some (1, s)
  rw [← hs]

-- The domain is the projection range, not an open ambient neighborhood.
private theorem admitted_velocity :
    AdmittedVariation proposal domain (0, 0) (1, 0) := by
  refine ⟨fun t : ℝ => (t, 0), rfl, ?_, Eventually.of_forall (fun _ => rfl)⟩
  exact (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))

example : producedState proposal '' {s | domain.admitted s} =
    {s | domain.admitted s} := admitted_image_eq proposal domain branch

-- Full ambient response kills the transverse vector; admitted response survives.
example : response proposal (0, 0) (0, 1) = 0 := by
  rw [section_response proposal proj action_formula]
  rfl

example (n : ℕ) : transport proposal n (0, 0) (1, 0) = (1, 0) :=
  transport_fixes_admitted_variation proposal domain
    (section_idempotent proposal proj action_formula proj_idempotent)
    (section_hasFDerivAt proposal proj action_formula _).differentiableAt
    admitted_velocity n

example (n : ℕ) : orbit proposal n (3, 0) = (3, 0) :=
  orbit_eq_of_idempotent proposal domain
    (section_idempotent proposal proj action_formula proj_idempotent)
    (show domain.admitted (3, 0) from rfl) n

-- A state-dependent constraint cannot gain a new failure on this variation.
example (test : (ℝ × ℝ) → (ℝ × ℝ) → ℝ) :
    (∃ n, test (orbit proposal n (0, 0)) (transport proposal n (0, 0) (1, 0)) ≠ 0) ↔
      test (0, 0) (1, 0) ≠ 0 :=
  future_detection_iff_initial proposal domain
    (section_idempotent proposal proj action_formula proj_idempotent)
    (section_hasFDerivAt proposal proj action_formula _).differentiableAt
    admitted_velocity test

-- For an arbitrary ambient test, the entire intersection really can contain
-- two different constraints: the initial C and the once-projected C ∘ proj.
-- C(a,b)=a+b gives independent constraints a+b=0 and a=0, hence bottom.
private def sumTest : (ℝ × ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ

example : recursiveConstraintSpace proposal (fun _ => sumTest) (0, 0) = ⊥ := by
  rw [section_constraintSpace proposal proj action_formula domain proj_idempotent
    (show domain.admitted (0, 0) from rfl)]
  apply eq_bot_iff.mpr
  intro v hv
  have h1 : v.1 + v.2 = 0 := hv.1
  have h2 : v.1 + 0 = 0 := hv.2
  change v = 0
  ext <;> dsimp <;> linarith

-- In contrast, the actual kernel-return test of this formula is identically
-- zero: recursive kernel stationarity does not itself select admission.
example (s : ℝ × ℝ) :
    recursiveConstraintSpace proposal (fderiv ℝ (kernelReturn proposal)) s = ⊤ :=
  section_return_constraintSpace proposal proj action_formula s

#print axioms recursive_domain_iff_fixed
#print axioms orbit_eq_of_idempotent
#print axioms response_fixes_admitted_variation
#print axioms transport_fixes_admitted_variation
#print axioms recursive_test_eq_initial
#print axioms future_detection_iff_initial
#print axioms section_producedState
#print axioms section_hasFDerivAt
#print axioms section_response
#print axioms section_idempotent
#print axioms section_transport_succ
#print axioms section_constraintSpace
#print axioms section_return_derivative
#print axioms section_return_constraintSpace
