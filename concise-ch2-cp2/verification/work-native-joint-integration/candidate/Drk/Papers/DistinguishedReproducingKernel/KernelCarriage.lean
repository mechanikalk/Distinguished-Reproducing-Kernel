-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
import Drk.Papers.DistinguishedReproducingKernel.KernelRealization
import Drk.Papers.DistinguishedReproducingKernel.RecursiveResponse

/-!
Read the maintained kernel from the SAME whole state.

The abstract carriage predicate alone cannot manufacture a projection from an
arbitrary State type. `KernelCarriage` records that structural realization:
where the internal kernel is read, and that proper carriage identifies it with
the maintained kernel. There is no symmetry or state-fixedness field.

Kernel symmetries, their fixed readouts, and section covariance are then
consequences of this identification. This concerns the carried kernel geometry;
it does not say that every extra content field is fixed by every symmetry.
-/

noncomputable section
namespace Drk.DRK

variable {Kernel State : Type*} [Zero Kernel]

/-- The kernel projection belonging to a structural realization of carriage.
Properness remains the datum's `properlyCarries` requirement; this structure
connects it to the actual internal kernel, rather than assuming a symmetry. -/
-- Review role: BRIDGE | KernelCarriage.KernelCarriage
structure KernelCarriage (P : ClosureProposal Kernel State) where
  kernelIn : State → Kernel
  carried : ∀ {state}, P.properlyCarries P.kernel state → kernelIn state = P.kernel

namespace KernelCarriage

variable {P : ClosureProposal Kernel State} (C : KernelCarriage P)

-- Review role: SUPPORT | KernelCarriage.kernelIn_eq
theorem kernelIn_eq (D : P.AdmittedDomain) {state : State} (hs : D.admitted state) :
    C.kernelIn state = P.kernel := C.carried (D.carries hs)

/-- Both internal kernels agree, while the whole states can differ. -/
-- Review role: SUPPORT | KernelCarriage.transition_kernelIn
theorem transition_kernelIn (D : P.AdmittedDomain) {state next : State}
    (h : D.Transition state next) :
    C.kernelIn state = P.kernel ∧ C.kernelIn next = P.kernel :=
  ⟨C.kernelIn_eq D h.1, C.kernelIn_eq D h.2.2⟩

/-- The same evaluator is applied to the kernel read from the whole state. -/
-- Review role: SUPPORT | KernelCarriage.value
def value {X V : Type*} (evaluate : Kernel → X → X → V) (state : State) : X → X → V :=
  evaluate (C.kernelIn state)

-- Review role: SUPPORT | KernelCarriage.value_eq
theorem value_eq {X V : Type*} (evaluate : Kernel → X → X → V)
    (D : P.AdmittedDomain) {state : State} (hs : D.admitted state) :
    C.value evaluate state = evaluate P.kernel := by
  unfold value
  rw [C.kernelIn_eq D hs]

/-- Symmetry of a kernel comparison, not fixedness of a whole state. -/
-- Review role: SUPPORT | KernelCarriage.Symmetry
def Symmetry {X V : Type*} (K : X → X → V) (f : X → X) : Prop :=
  ∀ z w, K (f z) (f w) = K z w

/-- The carried kernel has exactly the same comparison symmetries as K.
Neither direction takes symmetry inheritance as a premise. -/
-- Review role: BRIDGE | KernelCarriage.symmetry_iff
theorem symmetry_iff {X V : Type*} (evaluate : Kernel → X → X → V)
    (D : P.AdmittedDomain) {state : State} (hs : D.admitted state) (f : X → X) :
    Symmetry (C.value evaluate state) f ↔ Symmetry (evaluate P.kernel) f := by
  rw [C.value_eq evaluate D hs]

-- Review role: BRIDGE | KernelCarriage.transition_symmetry
theorem transition_symmetry {X V : Type*} (evaluate : Kernel → X → X → V)
    (D : P.AdmittedDomain) {state next : State} (h : D.Transition state next)
    (f : X → X) :
    Symmetry (C.value evaluate state) f ↔ Symmetry (C.value evaluate next) f := by
  rw [C.symmetry_iff evaluate D h.1, C.symmetry_iff evaluate D h.2.2]

/-- A fixed geometric readout of the same four kernel values inherits symmetry. -/
-- Review role: SUPPORT | KernelCarriage.readout_invariant
theorem readout_invariant {X V W : Type*} (evaluate : Kernel → X → X → V)
    (D : P.AdmittedDomain) {state : State} (hs : D.admitted state)
    (f : X → X) (hf : Symmetry (evaluate P.kernel) f)
    (readout : V → V → V → V → W) (z w : X) :
    readout (C.value evaluate state (f z) (f z)) (C.value evaluate state (f z) (f w))
      (C.value evaluate state (f w) (f z)) (C.value evaluate state (f w) (f w)) =
    readout (C.value evaluate state z z) (C.value evaluate state z w)
      (C.value evaluate state w z) (C.value evaluate state w w) := by
  have h := (C.symmetry_iff evaluate D hs f).mpr hf
  rw [h z z, h z w, h w z, h w w]

-- Review role: SUPPORT | KernelCarriage.iterate_kernelIn
theorem iterate_kernelIn [Zero State] (D : P.AdmittedDomain) (B : D.ReproductiveBranch)
    {state : State} (hs : D.admitted state) (n : ℕ) :
    C.kernelIn ((P.successor^[n]) state) = P.kernel :=
  C.kernelIn_eq D (RecursiveResponse.orbit_admitted P D B hs n)

-- Review role: BRIDGE | KernelCarriage.iterate_symmetry
theorem iterate_symmetry [Zero State] {X V : Type*}
    (evaluate : Kernel → X → X → V) (D : P.AdmittedDomain) (B : D.ReproductiveBranch)
    {state : State} (hs : D.admitted state) (n : ℕ) (f : X → X) :
    Symmetry (C.value evaluate ((P.successor^[n]) state)) f ↔
      Symmetry (evaluate P.kernel) f :=
  C.symmetry_iff evaluate D (RecursiveResponse.orbit_admitted P D B hs n) f

/-- Explicitly connects to the orbit used by the existing response theorems. -/
-- Review role: SUPPORT | KernelCarriage.orbit_kernelIn
theorem orbit_kernelIn {E : Type*} [NormedAddCommGroup E]
    {P : ClosureProposal Kernel E} (C : KernelCarriage P)
    (D : P.AdmittedDomain) (B : D.ReproductiveBranch)
    {state : E} (hs : D.admitted state) (n : ℕ) :
    C.kernelIn (RecursiveResponse.orbit P n state) = P.kernel :=
  C.iterate_kernelIn D B hs n

end KernelCarriage

namespace KernelRealization

variable {P : ClosureProposal Kernel State} {H X : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H X ℂ]

-- Review role: BRIDGE | KernelCarriage.carried_value
theorem carried_value (R : KernelRealization P H X) (C : KernelCarriage P)
    (D : P.AdmittedDomain) {state : State} (hs : D.admitted state) (z w : X) :
    C.value R.evaluate state z w = R.value z w :=
  congrFun (congrFun (C.value_eq R.evaluate D hs) z) w

/-- The existing kernel sections evaluate the kernel INSIDE the admitted state. -/
-- Review role: BRIDGE | KernelCarriage.carried_section_apply
theorem carried_section_apply (R : KernelRealization P H X) (C : KernelCarriage P)
    (D : P.AdmittedDomain) {state : State} (hs : D.admitted state) (z w : X) :
    R.sectionAt z w = C.value R.evaluate state w z := by
  rw [R.carried_value C D hs, R.section_apply]

/-- The internal kernel symmetry transports the same existing sections. -/
-- Review role: BRIDGE | KernelCarriage.carried_section_symmetry
theorem carried_section_symmetry (R : KernelRealization P H X) (C : KernelCarriage P)
    (D : P.AdmittedDomain) {state : State} (hs : D.admitted state)
    (f : X ≃ X) (hf : KernelCarriage.Symmetry (C.value R.evaluate state) f) (z w : X) :
    R.sectionAt (f z) w = R.sectionAt z (f.symm w) := by
  rw [R.carried_section_apply C D hs, R.carried_section_apply C D hs]
  simpa only [f.apply_symm_apply] using hf (f.symm w) z

end KernelRealization
end Drk.DRK
