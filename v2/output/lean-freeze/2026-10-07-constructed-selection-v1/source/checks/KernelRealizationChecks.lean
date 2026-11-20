import Drk.Papers.DistinguishedReproducingKernel.KernelRealization
import Drk.Papers.DistinguishedReproducingKernel.RecursiveResponse
import Drk.Papers.DistinguishedReproducingKernel.KernelCarriage

/-! Exercise one maintained kernel with an evolving carried state, and the
constructor that obtains all kernel views from the positive kernel itself.
The first model tests the interface; it is not an intrinsic DRK construction. -/

noncomputable section
open Drk.DRK
open scoped InnerProductSpace

private instance : RKHS ℂ ℂ Unit ℂ where
  coeCLM := ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.id ℂ ℂ)
  coeCLM_injective := by
    intro z w h
    exact congrFun h ()

private def datum : ClosureProposal ℂ (ℂ × ℤ) where
  kernel := 1
  kernel_ne_zero := one_ne_zero
  properlyCarries := fun k state => state.1 = k
  action := fun state => some (1, (1, state.2 + 1))

private def admitted : datum.AdmittedDomain where
  admitted := fun state => state.1 = 1
  wellDefined := fun _ => ⟨_, rfl⟩
  carries := fun h => h
  prior := by
    rintro ⟨k, n⟩ hk
    change k = 1 at hk
    subst k
    refine ⟨(1, n - 1), rfl, ?_⟩
    change datum.action (1, n - 1) = some (datum.kernel, (1, n))
    simp [datum]

private theorem branch : admitted.ReproductiveBranch := by
  refine ⟨⟨(1, 0), rfl⟩, ?_⟩
  intro state h
  exact ⟨(1, state.2 + 1), h, rfl, rfl⟩

private def realization : KernelRealization datum ℂ Unit where
  evaluate := fun k z w => k * RKHS.kernel ℂ z w 1
  maintained := by intro z w; simp [datum]

-- This reads the actual first field of the state. No symmetry is supplied.
private def carriage : KernelCarriage datum where
  kernelIn := Prod.fst
  carried := fun hs => hs

example (n : ℤ) : carriage.kernelIn (1, n) = datum.kernel :=
  carriage.kernelIn_eq admitted rfl

example (n : ℕ) :
    carriage.kernelIn ((datum.successor^[n]) (1, 0)) = datum.kernel :=
  carriage.iterate_kernelIn admitted branch (state := (1, 0)) rfl n

example (n : ℤ) : realization.sectionAt () () =
    carriage.value realization.evaluate (1, n) () () :=
  realization.carried_section_apply carriage admitted (state := (1, n)) rfl () ()

-- Same-input determinism is compatible with changed whole states and
-- exactly the same internal kernel at both ends of a real transition.
example (n : ℤ) :
    carriage.kernelIn (1, n) = carriage.kernelIn (1, n + 1) ∧
      datum.successor (1, n) ≠ (1, n) := by
  refine ⟨rfl, ?_⟩
  intro h
  have hn : n + 1 = n := congrArg Prod.snd h
  omega

-- The successor is extracted from the datum even when the content evolves.
example (n : ℤ) : datum.successor (1, n) = (1, n + 1) := rfl

example (n : ℤ) : datum.successor (1, n) ≠ (1, n) := by
  intro h
  have hn : n + 1 = n := congrArg Prod.snd h
  omega

-- At each actual recursive return, the same kernel is carried and evaluated.
example (n : ℕ) :
    datum.action (RecursiveResponse.orbit datum n (1, 0)) =
      some (datum.kernel, RecursiveResponse.orbit datum (n + 1) (1, 0)) :=
  RecursiveResponse.orbit_output datum admitted branch (s := (1, 0)) rfl n

example (n : ℤ) : realization.evaluate 1 () () = realization.value () () :=
  realization.returned_value (state := (1, n)) rfl admitted ⟨rfl, rfl, rfl⟩ () ()

-- Section evaluation and section pairing have no separate kernel parameter.
example : realization.sectionAt () () = realization.value () () :=
  realization.section_apply () ()

example : ⟪realization.sectionAt (), realization.sectionAt ()⟫_ℂ =
    realization.value () () := realization.section_inner () ()

-- On the generated-RKHS path, no maintained-kernel identification is supplied.
example {State X : Type*}
    (P : ClosureProposal (Matrix X X (ℂ →L[ℂ] ℂ)) State) [Fact P.kernel.PosSemidef]
    (z w : X) : (KernelRealization.ofKernel P).sectionAt z w = P.kernel w z 1 :=
  (KernelRealization.ofKernel P).section_apply z w

#print axioms KernelRealization.value_eq
#print axioms KernelRealization.section_apply
#print axioms KernelRealization.section_inner
#print axioms KernelRealization.returned_value
#print axioms KernelRealization.ofScalarKernel
#print axioms KernelRealization.ofKernel
#print axioms KernelCarriage.kernelIn_eq
#print axioms KernelCarriage.transition_kernelIn
#print axioms KernelCarriage.value_eq
#print axioms KernelCarriage.symmetry_iff
#print axioms KernelCarriage.transition_symmetry
#print axioms KernelCarriage.readout_invariant
#print axioms KernelCarriage.iterate_kernelIn
#print axioms KernelCarriage.iterate_symmetry
#print axioms KernelCarriage.orbit_kernelIn
#print axioms KernelRealization.carried_value
#print axioms KernelRealization.carried_section_apply
#print axioms KernelRealization.carried_section_symmetry
