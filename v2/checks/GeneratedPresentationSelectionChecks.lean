import Drk.Papers.NoFreeParameters.GeneratedPresentationSelection

#print axioms Drk.FPL.GeneratedPresentationSelection.canonical_return_of_future_presentation
#print axioms Drk.FPL.GeneratedPresentationSelection.quadratic_of_future_presentation
#print axioms Drk.FPL.GeneratedPresentationSelection.dimension_le_two_of_future_presentation
#print axioms Drk.FPL.GeneratedPresentationSelection.dimension_two_of_future_presentation
#print axioms Drk.FPL.GeneratedPresentationSelection.dimension_two_of_shared_constructor
#print axioms Drk.FPL.GeneratedPresentationSelection.presentation_limit_iff_kernel_return
#print axioms Drk.FPL.GeneratedPresentationSelection.presentation_limit_iff_quadratic
#print axioms Drk.FPL.GeneratedPresentationSelection.exists_future_presentation_iff_quadratic_pair
#print axioms Drk.FPL.GeneratedPresentationSelection.exists_future_presentation_iff_dimension_two

/-! Constructor-specific regression: the constant presentation below describes
the already defined computed action. It is not a construction of C3 or a claim
that all intrinsic DRK presentations have this form. The second component is
an independently changing integer, so kernel exactness cannot freeze it. -/

noncomputable section
namespace GeneratedPresentationSelectionChecks

open Drk.DRK Drk.DRK.RecursiveResponse Drk.FPL Filter Topology
open GlobalReturnSelection CommutatorSelection KernelJetCarrier

private abbrev TestState := Kernel 2 × ℤ

private def u : Coordinate 2 := ![1, 0]
private def v : Coordinate 2 := CarriedAnchorFrame.companion 1 u
private def advance (s : TestState) : TestState := (s.1, s.2 + 1)
private def P : ClosureProposal (Kernel 2) TestState :=
  proposal false 2 u v Prod.fst (fun _ => True) advance

private def presentations : Analytic.Presentations TestState (Kernel 2 × TestState) ℕ where
  presentation := fun _ => Unit
  nonempty := fun _ => ⟨()⟩
  value := fun s _ _ => (returnedKernel 2 u v Prod.fst s, advance s)

private theorem realizes : Analytic.Realizes presentations atTop P := by
  intro s output
  constructor
  · intro hout
    have he : (returnedKernel 2 u v Prod.fst s, advance s) = output :=
      Option.some.inj hout
    subst output
    intro p
    exact tendsto_const_nhds
  · intro hstable
    have hconst : Tendsto (presentations.value s ()) atTop
        (𝓝 (returnedKernel 2 u v Prod.fst s, advance s)) := tendsto_const_nhds
    have he := tendsto_nhds_unique (hstable ()) hconst
    subst output
    rfl

private theorem computed_return (s : TestState) (hs : s.1 = kernel false 3) :
    returnedKernel 2 u v Prod.fst s = kernel false 3 := by
  have hunitary : (tangentGenerator u v).conjTranspose * tangentGenerator u v = 1 := by
    exact GlobalReturnSuccessor.sharedReturn_unitary 1 u (by norm_num)
      (by norm_num [u, Fin.sum_univ_two])
  funext z w
  change s.1 ((tangentGenerator u v).mulVec z)
    ((tangentGenerator u v).mulVec w) = kernel false 3 z w
  rw [hs]
  exact KernelSectionTransport.kernel_unitary_invariant false 3 _ hunitary z w

private def domain : P.AdmittedDomain where
  admitted := fun s => s.1 = kernel false 3
  wellDefined := fun _ => ⟨_, rfl⟩
  carries := fun hs => ⟨hs, trivial⟩
  prior := by
    intro s hs
    refine ⟨(s.1, s.2 - 1), hs, ?_⟩
    change some (returnedKernel 2 u v Prod.fst (s.1, s.2 - 1),
      advance (s.1, s.2 - 1)) = some (kernel false 3, s)
    rw [computed_return (s.1, s.2 - 1) hs]
    congr 1
    apply Prod.ext
    · rfl
    · simp [advance]

private theorem branch : domain.ReproductiveBranch where
  nonempty := ⟨(kernel false 3, 0), rfl⟩
  continues := by
    intro s hs
    refine ⟨advance s, hs, ?_, hs⟩
    change some (returnedKernel 2 u v Prod.fst s, advance s) =
      some (kernel false 3, advance s)
    rw [computed_return s hs]

-- The new endpoint consumes the actual formula of the existing constructor.
example : 2 = 2 :=
  GeneratedPresentationSelection.dimension_two_of_shared_constructor
    false 2 u v Prod.fst (fun _ => True) advance presentations atTop realizes domain branch (by omega)

-- No equation requiring a fixed whole successor was introduced.
example (s : TestState) : P.successor s ≠ s := by
  intro he
  have h := congrArg Prod.snd he
  change s.2 + 1 = s.2 at h
  omega

-- The core endpoint can be used at a later actual event, using only its
-- scalar readouts. The canonical identity follows from the carried field.
example : tangentGenerator u v * tangentGenerator u v = -1 := by
  let C := carriage false 2 u v Prod.fst (fun _ => True) advance
  apply GeneratedPresentationSelection.quadratic_of_future_presentation
    false 2 presentations atTop P realizes C domain branch
    (s := (kernel false 3, 0)) rfl rfl 3 () u v
  intro z w
  exact tendsto_const_nhds

end GeneratedPresentationSelectionChecks
