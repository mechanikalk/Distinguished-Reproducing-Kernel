import Drk.Upstream.Geometry.BergmanKernel
import Drk.Upstream.Geometry.KahlerPotential
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Set.Basic

/-!
# Shared Reproduction Vocabulary

This file contains paper-independent vocabulary used by the Fixed Point Law
paper and its companion rigidity notes.
-/

namespace Drk

open Upstream

universe u

/-- A minimal abstract reproduction problem.

The concrete implementation will eventually enrich `Point`, `Kernel`, and
`Closure` tracks the maintained-kernel component of the closure operation.
The full closed state is recorded separately by `ExactClosedState`, so exact
reproduction does not collapse the whole state back to the kernel.
-/
structure ReproductionProblem where
  Point : Type u
  Kernel : Point -> Point -> Complex
  Closure : (Point -> Point -> Complex) -> (Point -> Point -> Complex)

/-- Optional geometric realization data for a reproduction problem.

This links paper layers to the upstream Bergman/Kähler vocabulary while keeping
the first pass flexible: not every abstract reproduction problem needs to carry
geometric data immediately.
-/
structure ReproductionGeometry (P : ReproductionProblem) where
  bergmanKernel : BergmanKernel P.Point
  kernel_eq_bergman : P.Kernel = bergmanKernel
  potential : KahlerPotential P.Point
  potential_eq_bergman : potential = KahlerPotential.fromBergmanKernel bergmanKernel

theorem ReproductionGeometry.kernel_eq_bergman_apply {P : ReproductionProblem}
    (G : ReproductionGeometry P) (z w : P.Point) :
    P.Kernel z w = G.bergmanKernel z w := by
  rw [G.kernel_eq_bergman]

theorem ReproductionGeometry.potential_eq_bergman_apply {P : ReproductionProblem}
    (G : ReproductionGeometry P) (z : P.Point) :
    G.potential z = (KahlerPotential.fromBergmanKernel G.bergmanKernel) z := by
  rw [G.potential_eq_bergman]

/-- The stored potential is the logarithmic Bergman potential of the
reproduction kernel diagonal. -/
theorem ReproductionGeometry.potential_eq_log_kernel_diagonal
    {P : ReproductionProblem} (G : ReproductionGeometry P) (z : P.Point) :
    G.potential z = Real.log (Complex.re (P.Kernel z z)) := by
  rw [G.potential_eq_bergman_apply z]
  simp [KahlerPotential.fromBergmanKernel, BergmanKernel.potential,
    BergmanKernel.diagonalReal, G.kernel_eq_bergman_apply z z]

namespace ReproductionGeometry

variable {P : ReproductionProblem}

/-- Build the geometric realization from a Bergman kernel identified with the
problem kernel.

This constructor makes the logarithmic potential a consequence of the selected
Bergman kernel, rather than a separately chosen field. -/
noncomputable def ofBergmanKernel
    (K : BergmanKernel P.Point) (hK : P.Kernel = K) :
    ReproductionGeometry P where
  bergmanKernel := K
  kernel_eq_bergman := hK
  potential := KahlerPotential.fromBergmanKernel K
  potential_eq_bergman := rfl

@[simp]
theorem ofBergmanKernel_bergmanKernel
    (K : BergmanKernel P.Point) (hK : P.Kernel = K) :
    (ofBergmanKernel K hK).bergmanKernel = K :=
  rfl

/-- The constructor stores the supplied kernel equality unchanged. -/
theorem ofBergmanKernel_kernel_eq_bergman
    (K : BergmanKernel P.Point) (hK : P.Kernel = K) :
    (ofBergmanKernel K hK).kernel_eq_bergman = hK :=
  rfl

@[simp]
theorem ofBergmanKernel_potential
    (K : BergmanKernel P.Point) (hK : P.Kernel = K) :
    (ofBergmanKernel K hK).potential =
      KahlerPotential.fromBergmanKernel K :=
  rfl

/-- The geometry built from a Bergman kernel has the Bergman logarithmic
potential by construction. -/
theorem ofBergmanKernel_potential_eq_bergman
    (K : BergmanKernel P.Point) (hK : P.Kernel = K) (z : P.Point) :
    (ofBergmanKernel K hK).potential z =
      (KahlerPotential.fromBergmanKernel K) z :=
  rfl

/-- The geometry built from a Bergman kernel immediately gives the
log-diagonal potential formula for the reproduction kernel. -/
theorem ofBergmanKernel_potential_eq_log_kernel_diagonal
    (K : BergmanKernel P.Point) (hK : P.Kernel = K) (z : P.Point) :
    (ofBergmanKernel K hK).potential z =
      Real.log (Complex.re (P.Kernel z z)) :=
  (ofBergmanKernel K hK).potential_eq_log_kernel_diagonal z

/-- Build the geometric realization from a Hermitian positive kernel with
strictly positive diagonal.

This is the upstream-facing constructor: it promotes the Hermitian kernel to a
Bergman kernel and then uses the canonical Bergman logarithmic potential. -/
noncomputable def ofHermitianKernel
    (K : HermitianKernel P.Point)
    (hdiag : K.HasStrictlyPositiveDiagonal)
    (hK : P.Kernel = K) :
    ReproductionGeometry P :=
  ofBergmanKernel (BergmanKernel.ofHermitian K hdiag) hK

@[simp]
theorem ofHermitianKernel_bergmanKernel
    (K : HermitianKernel P.Point)
    (hdiag : K.HasStrictlyPositiveDiagonal)
    (hK : P.Kernel = K) :
    (ofHermitianKernel K hdiag hK).bergmanKernel =
      BergmanKernel.ofHermitian K hdiag :=
  rfl

@[simp]
theorem ofHermitianKernel_potential
    (K : HermitianKernel P.Point)
    (hdiag : K.HasStrictlyPositiveDiagonal)
    (hK : P.Kernel = K) :
    (ofHermitianKernel K hdiag hK).potential =
      KahlerPotential.fromBergmanKernel
        (BergmanKernel.ofHermitian K hdiag) :=
  rfl

/-- The geometry built from a Hermitian positive kernel has the Bergman
logarithmic potential by construction. -/
theorem ofHermitianKernel_potential_eq_bergman
    (K : HermitianKernel P.Point)
    (hdiag : K.HasStrictlyPositiveDiagonal)
    (hK : P.Kernel = K) (z : P.Point) :
    (ofHermitianKernel K hdiag hK).potential z =
      (KahlerPotential.fromBergmanKernel
        (BergmanKernel.ofHermitian K hdiag)) z :=
  rfl

/-- The Hermitian-kernel geometry constructor immediately gives the
log-diagonal potential formula for the reproduction kernel. -/
theorem ofHermitianKernel_potential_eq_log_kernel_diagonal
    (K : HermitianKernel P.Point)
    (hdiag : K.HasStrictlyPositiveDiagonal)
    (hK : P.Kernel = K) (z : P.Point) :
    (ofHermitianKernel K hdiag hK).potential z =
      Real.log (Complex.re (P.Kernel z z)) :=
  (ofHermitianKernel K hdiag hK).potential_eq_log_kernel_diagonal z

end ReproductionGeometry

/-- A closed reproduction state produced by exact DRK closure.

The primitive output should be read as `T_K(Σ) = (K, Σ')`: the maintained
kernel component is the original kernel `K`, while the closed state `Σ'`
properly extends the singleton state generated by that kernel.
-/
structure ExactClosedState (P : ReproductionProblem.{u}) where
  State : Type u
  inputState : Set State
  closedState : Set State
  kernelPart : State
  maintainedKernel : P.Point -> P.Point -> Complex
  stateClosure : Set State -> (P.Point -> P.Point -> Complex) × Set State
  closure_preserves_kernel_component : P.Closure P.Kernel = maintainedKernel
  stateClosure_inputState_eq : stateClosure inputState = (maintainedKernel, closedState)
  maintainedKernel_eq : maintainedKernel = P.Kernel
  kernel_mem_inputState : kernelPart ∈ inputState
  kernel_mem_closedState : kernelPart ∈ closedState
  extraState : State
  extra_mem_closedState : extraState ∈ closedState
  extra_ne_kernelPart : extraState ≠ kernelPart

/-- Paper-facing constructor for exact closed states.

This is the structured form of the primitive law `T_K(Σ) = (K, Σ')` with the
maintained kernel strictly contained in the closed state: the constructor keeps
the state-transform value, the preserved kernel component, and a concrete
extra closed-state witness in one package. -/
def exactClosedState {P : ReproductionProblem.{u}}
    (State : Type u)
    (inputState closedState : Set State)
    (kernelPart : State)
    (maintainedKernel : P.Point -> P.Point -> Complex)
    (stateClosure :
      Set State -> (P.Point -> P.Point -> Complex) × Set State)
    (closure_preserves_kernel_component :
      P.Closure P.Kernel = maintainedKernel)
    (stateClosure_inputState_eq :
      stateClosure inputState = (maintainedKernel, closedState))
    (maintainedKernel_eq : maintainedKernel = P.Kernel)
    (kernel_mem_inputState : kernelPart ∈ inputState)
    (kernel_mem_closedState : kernelPart ∈ closedState)
    (extraState : State)
    (extra_mem_closedState : extraState ∈ closedState)
    (extra_ne_kernelPart : extraState ≠ kernelPart) :
    ExactClosedState P where
  State := State
  inputState := inputState
  closedState := closedState
  kernelPart := kernelPart
  maintainedKernel := maintainedKernel
  stateClosure := stateClosure
  closure_preserves_kernel_component := closure_preserves_kernel_component
  stateClosure_inputState_eq := stateClosure_inputState_eq
  maintainedKernel_eq := maintainedKernel_eq
  kernel_mem_inputState := kernel_mem_inputState
  kernel_mem_closedState := kernel_mem_closedState
  extraState := extraState
  extra_mem_closedState := extra_mem_closedState
  extra_ne_kernelPart := extra_ne_kernelPart

section ExactClosedStateConstructor

variable {P : ReproductionProblem.{u}}
variable (State : Type u)
variable (inputState closedState : Set State)
variable (kernelPart : State)
variable (maintainedKernel : P.Point -> P.Point -> Complex)
variable (stateClosure :
  Set State -> (P.Point -> P.Point -> Complex) × Set State)
variable (closure_preserves_kernel_component :
  P.Closure P.Kernel = maintainedKernel)
variable (stateClosure_inputState_eq :
  stateClosure inputState = (maintainedKernel, closedState))
variable (maintainedKernel_eq : maintainedKernel = P.Kernel)
variable (kernel_mem_inputState : kernelPart ∈ inputState)
variable (kernel_mem_closedState : kernelPart ∈ closedState)
variable (extraState : State)
variable (extra_mem_closedState : extraState ∈ closedState)
variable (extra_ne_kernelPart : extraState ≠ kernelPart)

@[simp]
theorem exactClosedState_inputState :
    (exactClosedState State inputState closedState kernelPart maintainedKernel
      stateClosure closure_preserves_kernel_component
      stateClosure_inputState_eq maintainedKernel_eq kernel_mem_inputState
      kernel_mem_closedState extraState extra_mem_closedState
      extra_ne_kernelPart).inputState = inputState :=
  rfl

@[simp]
theorem exactClosedState_closedState :
    (exactClosedState State inputState closedState kernelPart maintainedKernel
      stateClosure closure_preserves_kernel_component
      stateClosure_inputState_eq maintainedKernel_eq kernel_mem_inputState
      kernel_mem_closedState extraState extra_mem_closedState
      extra_ne_kernelPart).closedState = closedState :=
  rfl

@[simp]
theorem exactClosedState_kernelPart :
    (exactClosedState State inputState closedState kernelPart maintainedKernel
      stateClosure closure_preserves_kernel_component
      stateClosure_inputState_eq maintainedKernel_eq kernel_mem_inputState
      kernel_mem_closedState extraState extra_mem_closedState
      extra_ne_kernelPart).kernelPart = kernelPart :=
  rfl

@[simp]
theorem exactClosedState_maintainedKernel :
    (exactClosedState State inputState closedState kernelPart maintainedKernel
      stateClosure closure_preserves_kernel_component
      stateClosure_inputState_eq maintainedKernel_eq kernel_mem_inputState
      kernel_mem_closedState extraState extra_mem_closedState
      extra_ne_kernelPart).maintainedKernel = maintainedKernel :=
  rfl

@[simp]
theorem exactClosedState_stateClosure :
    (exactClosedState State inputState closedState kernelPart maintainedKernel
      stateClosure closure_preserves_kernel_component
      stateClosure_inputState_eq maintainedKernel_eq kernel_mem_inputState
      kernel_mem_closedState extraState extra_mem_closedState
      extra_ne_kernelPart).stateClosure = stateClosure :=
  rfl

@[simp]
theorem exactClosedState_extraState :
    (exactClosedState State inputState closedState kernelPart maintainedKernel
      stateClosure closure_preserves_kernel_component
      stateClosure_inputState_eq maintainedKernel_eq kernel_mem_inputState
      kernel_mem_closedState extraState extra_mem_closedState
      extra_ne_kernelPart).extraState = extraState :=
  rfl

end ExactClosedStateConstructor

namespace ExactClosedState

variable {P : ReproductionProblem} (S : ExactClosedState P)

/-- The exact closed state preserves the original kernel as its maintained
kernel component. -/
theorem preserved_kernel_eq : S.maintainedKernel = P.Kernel :=
  S.maintainedKernel_eq

/-- The kernel component of the closure output is the maintained kernel. -/
theorem closure_component_eq : P.Closure P.Kernel = S.maintainedKernel :=
  S.closure_preserves_kernel_component

/-- The paper-facing exact state-transform value at the input state `Σ`.

This is the formal `T_K(Σ)` side of the primitive law.  The separate field
`P.Closure` still tracks only the maintained-kernel component used in scalar
closure arguments. -/
theorem stateClosure_inputState_eq_output :
    S.stateClosure S.inputState = (S.maintainedKernel, S.closedState) :=
  S.stateClosure_inputState_eq

/-- In paper notation, `T_K(Σ) = (K, Σ')`. -/
theorem stateClosure_inputState_eq_kernel_closedState :
    S.stateClosure S.inputState = (P.Kernel, S.closedState) := by
  rw [S.stateClosure_inputState_eq, S.maintainedKernel_eq]

/-- The full exact-closure output, in the paper notation `(K, Σ')`.

The first component is the maintained kernel component and the second component
is the richer closed state. -/
def closureOutput : (P.Point -> P.Point -> Complex) × Set S.State :=
  S.stateClosure S.inputState

/-- The first component of the exact-closure output is the original kernel. -/
theorem closureOutput_kernelComponent :
    S.closureOutput.1 = P.Kernel := by
  rw [closureOutput, S.stateClosure_inputState_eq]
  exact S.maintainedKernel_eq

/-- The second component of the exact-closure output is the closed state `Σ'`. -/
theorem closureOutput_closedState :
    S.closureOutput.2 = S.closedState := by
  rw [closureOutput, S.stateClosure_inputState_eq]

/-- Exact closure has paper-facing output `(K, Σ')`, while `K` remains only the
first component. -/
theorem closureOutput_eq_kernel_closedState :
    S.closureOutput = (P.Kernel, S.closedState) := by
  rw [closureOutput, S.stateClosure_inputState_eq, S.maintainedKernel_eq]

/-- The singleton substate represented by the maintained kernel. -/
def kernelSubstate : Set S.State :=
  {S.kernelPart}

/-- The maintained-kernel representative belongs to the maintained-kernel
singleton substate. -/
@[simp]
theorem kernelPart_mem_kernelSubstate :
    S.kernelPart ∈ S.kernelSubstate := by
  rw [kernelSubstate, Set.mem_singleton_iff]

/-- The original kernel is contained in the closed state `Σ'`. -/
theorem kernel_mem : S.kernelPart ∈ S.closedState :=
  S.kernel_mem_closedState

/-- The input state `Σ` already contains the maintained-kernel part. -/
theorem kernel_mem_input : S.kernelPart ∈ S.inputState :=
  S.kernel_mem_inputState

/-- The kernel singleton is contained in the closed state `Σ'`. -/
theorem kernelSubstate_subset_closedState :
    S.kernelSubstate ⊆ S.closedState := by
  intro x hx
  rw [kernelSubstate, Set.mem_singleton_iff] at hx
  rw [hx]
  exact S.kernel_mem_closedState

/-- The closed state `Σ'` is strictly richer than the maintained kernel. -/
theorem kernelSubstate_ssubset_closedState :
    S.kernelSubstate ⊂ S.closedState := by
  constructor
  · exact S.kernelSubstate_subset_closedState
  · intro hsubset
    have hx : S.extraState ∈ S.kernelSubstate :=
      hsubset S.extra_mem_closedState
    rw [kernelSubstate, Set.mem_singleton_iff] at hx
    exact S.extra_ne_kernelPart hx

/-- The primitive state transform has output `(K, Σ')`, and the same closed
state keeps the maintained kernel as a proper substate of `Σ'`. -/
theorem stateClosure_inputState_eq_kernel_closedState_and_kernelSubstate_ssubset :
    S.stateClosure S.inputState = (P.Kernel, S.closedState) ∧
      S.kernelSubstate ⊂ S.closedState :=
  ⟨S.stateClosure_inputState_eq_kernel_closedState,
    S.kernelSubstate_ssubset_closedState⟩

/-- Exact closure outputs `(K, Σ')` and, for the same closed state witness,
keeps the maintained kernel as a proper substate of `Σ'`. -/
theorem closureOutput_eq_kernel_closedState_and_kernelSubstate_ssubset :
    S.closureOutput = (P.Kernel, S.closedState) ∧
      S.kernelSubstate ⊂ S.closedState :=
  ⟨S.closureOutput_eq_kernel_closedState, S.kernelSubstate_ssubset_closedState⟩

/-- The maintained kernel does not exhaust the exact closed state. -/
theorem kernelSubstate_ne_closedState :
    S.kernelSubstate ≠ S.closedState := by
  intro hEq
  have hreverse : S.closedState ⊆ S.kernelSubstate := by
    intro x hx
    rw [← hEq] at hx
    exact hx
  exact S.kernelSubstate_ssubset_closedState.2 hreverse

/-- A concrete witness that `Σ'` has content beyond the maintained kernel. -/
theorem has_extra_state :
    ∃ x : S.State, x ∈ S.closedState ∧ x ∉ S.kernelSubstate :=
  ⟨S.extraState, S.extra_mem_closedState, by
    intro hx
    rw [kernelSubstate, Set.mem_singleton_iff] at hx
    exact S.extra_ne_kernelPart hx⟩

/-- The extra closed-state representative is not in the maintained-kernel
singleton substate. -/
theorem extraState_not_mem_kernelSubstate :
    S.extraState ∉ S.kernelSubstate := by
  intro hx
  rw [kernelSubstate, Set.mem_singleton_iff] at hx
  exact S.extra_ne_kernelPart hx

/-- The maintained-kernel representative and the extra closed-state
representative are distinct. -/
theorem kernelPart_ne_extraState : S.kernelPart ≠ S.extraState :=
  S.extra_ne_kernelPart.symm

/-- The same closed state contains the maintained-kernel representative and a
concrete extra representative outside the maintained-kernel substate. -/
theorem closedState_contains_kernel_and_extra :
    S.kernelPart ∈ S.closedState ∧
      S.extraState ∈ S.closedState ∧
        S.extraState ∉ S.kernelSubstate :=
  ⟨S.kernel_mem_closedState, S.extra_mem_closedState,
    S.extraState_not_mem_kernelSubstate⟩

/-- The primitive state transform has output `(K, Σ')`, and the same closed
state contains content outside the maintained kernel. -/
theorem stateClosure_inputState_eq_kernel_closedState_and_has_extra_state :
    S.stateClosure S.inputState = (P.Kernel, S.closedState) ∧
      ∃ x : S.State, x ∈ S.closedState ∧ x ∉ S.kernelSubstate :=
  ⟨S.stateClosure_inputState_eq_kernel_closedState, S.has_extra_state⟩

/-- Exact closure outputs `(K, Σ')` and, for the same closed-state witness,
exhibits content in `Σ'` outside the maintained kernel. -/
theorem closureOutput_eq_kernel_closedState_and_has_extra_state :
    S.closureOutput = (P.Kernel, S.closedState) ∧
      ∃ x : S.State, x ∈ S.closedState ∧ x ∉ S.kernelSubstate :=
  ⟨S.closureOutput_eq_kernel_closedState, S.has_extra_state⟩

/-- The primitive state transform has output `(K, Σ')`, while the same closed
state contains both the maintained-kernel representative and an extra
representative outside the maintained-kernel substate. -/
theorem stateClosure_inputState_eq_kernel_closedState_and_contains_kernel_and_extra :
    S.stateClosure S.inputState = (P.Kernel, S.closedState) ∧
      S.kernelPart ∈ S.closedState ∧
        S.extraState ∈ S.closedState ∧
          S.extraState ∉ S.kernelSubstate :=
  ⟨S.stateClosure_inputState_eq_kernel_closedState,
    S.closedState_contains_kernel_and_extra⟩

/-- Exact closure outputs `(K, Σ')`, while the same closed state contains both
the maintained-kernel representative and an extra representative outside the
maintained-kernel substate. -/
theorem closureOutput_eq_kernel_closedState_and_contains_kernel_and_extra :
    S.closureOutput = (P.Kernel, S.closedState) ∧
      S.kernelPart ∈ S.closedState ∧
        S.extraState ∈ S.closedState ∧
          S.extraState ∉ S.kernelSubstate :=
  ⟨S.closureOutput_eq_kernel_closedState,
    S.closedState_contains_kernel_and_extra⟩

end ExactClosedState

/-- Exact fixed point reproduction in the DRK sense.

This is not the assertion that the maintained kernel exhausts the closed state.
It asserts the existence of a closed state `Σ'` in which `K` is preserved and
properly contained.
-/
def ExactFixedPoint (P : ReproductionProblem.{u}) : Prop :=
  Nonempty (ExactClosedState.{u} P)

namespace ExactClosedState

variable {P : ReproductionProblem}

/-- A concrete exact closed-state witness gives the proposition-level exact
fixed-point package. -/
theorem toExactFixedPoint (S : ExactClosedState P) : ExactFixedPoint P :=
  ⟨S⟩

end ExactClosedState

namespace ExactFixedPoint

variable {P : ReproductionProblem}

/-- Extract a concrete exact closed-state witness from exact fixed-point
reproduction.  This keeps the primitive state-transform witness available when
later arguments need to refer to the same `Σ'` rather than only an existential
projection. -/
noncomputable def data (h : ExactFixedPoint P) : ExactClosedState.{u} P :=
  Classical.choice h

/-- The selected exact closed-state witness preserves the maintained kernel. -/
theorem data_maintainedKernel_eq (h : ExactFixedPoint P) :
    h.data.maintainedKernel = P.Kernel :=
  h.data.maintainedKernel_eq

/-- The selected exact closed-state witness has the primitive state-transform
form `T_K(Σ) = (K, Σ')`. -/
theorem data_stateClosure_inputState_eq_kernel_closedState
    (h : ExactFixedPoint P) :
    h.data.stateClosure h.data.inputState = (P.Kernel, h.data.closedState) :=
  h.data.stateClosure_inputState_eq_kernel_closedState

/-- The selected exact closed-state witness has pair output `(K, Σ')`. -/
theorem data_closureOutput_eq_kernel_closedState (h : ExactFixedPoint P) :
    h.data.closureOutput = (P.Kernel, h.data.closedState) :=
  h.data.closureOutput_eq_kernel_closedState

/-- The selected exact closed-state witness keeps the maintained kernel as a
proper substate of the closed state. -/
theorem data_kernelSubstate_ssubset_closedState (h : ExactFixedPoint P) :
    h.data.kernelSubstate ⊂ h.data.closedState :=
  h.data.kernelSubstate_ssubset_closedState

/-- The selected exact closed-state witness simultaneously has primitive
state-transform output `(K, Σ')` and strict maintained-kernel containment. -/
theorem data_stateClosure_inputState_eq_kernel_closedState_and_kernelProperSubstate
    (h : ExactFixedPoint P) :
    h.data.stateClosure h.data.inputState =
        (P.Kernel, h.data.closedState) ∧
      h.data.kernelSubstate ⊂ h.data.closedState :=
  h.data.stateClosure_inputState_eq_kernel_closedState_and_kernelSubstate_ssubset

/-- The selected exact closed-state witness does not identify the maintained
kernel with the whole closed state. -/
theorem data_kernelSubstate_ne_closedState (h : ExactFixedPoint P) :
    h.data.kernelSubstate ≠ h.data.closedState :=
  h.data.kernelSubstate_ne_closedState

/-- The selected exact closed-state witness contains content outside the
maintained-kernel substate. -/
theorem data_has_extra_state (h : ExactFixedPoint P) :
    ∃ x : h.data.State,
      x ∈ h.data.closedState ∧ x ∉ h.data.kernelSubstate :=
  h.data.has_extra_state

/-- The selected exact closed-state witness contains both the maintained-kernel
representative and a concrete extra representative outside the maintained
kernel. -/
theorem data_closedState_contains_kernel_and_extra (h : ExactFixedPoint P) :
    h.data.kernelPart ∈ h.data.closedState ∧
      h.data.extraState ∈ h.data.closedState ∧
        h.data.extraState ∉ h.data.kernelSubstate :=
  h.data.closedState_contains_kernel_and_extra

/-- The selected exact closed-state witness simultaneously has primitive
state-transform output `(K, Σ')` and a concrete extra closed-state element. -/
theorem data_stateClosure_inputState_eq_kernel_closedState_and_has_extra_state
    (h : ExactFixedPoint P) :
    h.data.stateClosure h.data.inputState =
        (P.Kernel, h.data.closedState) ∧
      ∃ x : h.data.State,
        x ∈ h.data.closedState ∧ x ∉ h.data.kernelSubstate :=
  h.data.stateClosure_inputState_eq_kernel_closedState_and_has_extra_state

/-- The selected exact closed-state witness simultaneously has pair output
`(K, Σ')` and strict maintained-kernel containment. -/
theorem data_closureOutput_eq_kernel_closedState_and_kernelProperSubstate
    (h : ExactFixedPoint P) :
    h.data.closureOutput = (P.Kernel, h.data.closedState) ∧
      h.data.kernelSubstate ⊂ h.data.closedState :=
  h.data.closureOutput_eq_kernel_closedState_and_kernelSubstate_ssubset

/-- The selected exact closed-state witness simultaneously has pair output
`(K, Σ')` and a concrete extra closed-state element. -/
theorem data_closureOutput_eq_kernel_closedState_and_has_extra_state
    (h : ExactFixedPoint P) :
    h.data.closureOutput = (P.Kernel, h.data.closedState) ∧
      ∃ x : h.data.State,
        x ∈ h.data.closedState ∧ x ∉ h.data.kernelSubstate :=
  h.data.closureOutput_eq_kernel_closedState_and_has_extra_state

/-- Exactness preserves the maintained kernel component. -/
theorem maintained_kernel_eq (h : ExactFixedPoint P) :
    ∃ S : ExactClosedState.{u} P, S.maintainedKernel = P.Kernel := by
  rcases h with ⟨S⟩
  exact ⟨S, S.maintainedKernel_eq⟩

/-- Exactness preserves the kernel component of the closure operation while
leaving the closed state itself richer than the kernel. -/
theorem closure_kernel_component_eq (h : ExactFixedPoint P) :
    P.Closure P.Kernel = P.Kernel := by
  rcases h with ⟨S⟩
  rw [S.closure_preserves_kernel_component, S.maintainedKernel_eq]

/-- Exactness has the primitive state-transform form `T_K(Σ) = (K, Σ')`. -/
theorem stateClosure_inputState_eq_kernel_closedState (h : ExactFixedPoint P) :
    ∃ S : ExactClosedState.{u} P,
      S.stateClosure S.inputState = (P.Kernel, S.closedState) := by
  rcases h with ⟨S⟩
  exact ⟨S, S.stateClosure_inputState_eq_kernel_closedState⟩

/-- Exactness carries a paper-facing pair output `(K, Σ')`. -/
theorem closure_output_eq_kernel_closedState (h : ExactFixedPoint P) :
    ∃ S : ExactClosedState.{u} P,
      S.closureOutput = (P.Kernel, S.closedState) := by
  rcases h with ⟨S⟩
  exact ⟨S, S.closureOutput_eq_kernel_closedState⟩

/-- Exactness places the original kernel inside the closed state. -/
theorem kernel_mem_closedState (h : ExactFixedPoint P) :
    ∃ S : ExactClosedState.{u} P, S.kernelPart ∈ S.closedState := by
  rcases h with ⟨S⟩
  exact ⟨S, S.kernel_mem_closedState⟩

/-- Exactness starts from an input state containing the maintained-kernel
part. -/
theorem kernel_mem_inputState (h : ExactFixedPoint P) :
    ∃ S : ExactClosedState.{u} P, S.kernelPart ∈ S.inputState := by
  rcases h with ⟨S⟩
  exact ⟨S, S.kernel_mem_inputState⟩

/-- Exactness keeps `K` as a proper substate of the closed state `Σ'`. -/
theorem kernel_properSubstate (h : ExactFixedPoint P) :
    ∃ S : ExactClosedState.{u} P, S.kernelSubstate ⊂ S.closedState := by
  rcases h with ⟨S⟩
  exact ⟨S, S.kernelSubstate_ssubset_closedState⟩

/-- Exactness produces one closed-state witness where the primitive
state-transform output is `(K, Σ')` and the maintained kernel is properly
contained in `Σ'`. -/
theorem stateClosure_inputState_eq_kernel_closedState_and_kernel_properSubstate
    (h : ExactFixedPoint P) :
    ∃ S : ExactClosedState.{u} P,
      S.stateClosure S.inputState = (P.Kernel, S.closedState) ∧
        S.kernelSubstate ⊂ S.closedState := by
  rcases h with ⟨S⟩
  exact ⟨S,
    S.stateClosure_inputState_eq_kernel_closedState_and_kernelSubstate_ssubset⟩

/-- Exactness produces one closed-state witness where the exact closure output
is `(K, Σ')` and the maintained kernel is properly contained in `Σ'`. -/
theorem closure_output_eq_kernel_closedState_and_kernel_properSubstate
    (h : ExactFixedPoint P) :
    ∃ S : ExactClosedState.{u} P,
      S.closureOutput = (P.Kernel, S.closedState) ∧
        S.kernelSubstate ⊂ S.closedState := by
  rcases h with ⟨S⟩
  exact ⟨S, S.closureOutput_eq_kernel_closedState_and_kernelSubstate_ssubset⟩

/-- Exactness never identifies the maintained-kernel substate with the whole
closed state. -/
theorem kernel_does_not_exhaust_closedState (h : ExactFixedPoint P) :
    ∃ S : ExactClosedState.{u} P, S.kernelSubstate ≠ S.closedState := by
  rcases h with ⟨S⟩
  exact ⟨S, S.kernelSubstate_ne_closedState⟩

/-- Exactness produces a closed-state witness outside the maintained-kernel
substate. -/
theorem closedState_has_extra_state (h : ExactFixedPoint P) :
    ∃ S : ExactClosedState.{u} P,
      ∃ x : S.State, x ∈ S.closedState ∧ x ∉ S.kernelSubstate := by
  rcases h with ⟨S⟩
  exact ⟨S, S.has_extra_state⟩

/-- Exactness produces one closed-state witness where the primitive
state-transform output is `(K, Σ')` and `Σ'` contains content outside the
maintained-kernel substate. -/
theorem stateClosure_inputState_eq_kernel_closedState_and_closedState_has_extra_state
    (h : ExactFixedPoint P) :
    ∃ S : ExactClosedState.{u} P,
      S.stateClosure S.inputState = (P.Kernel, S.closedState) ∧
        ∃ x : S.State, x ∈ S.closedState ∧ x ∉ S.kernelSubstate := by
  rcases h with ⟨S⟩
  exact ⟨S, S.stateClosure_inputState_eq_kernel_closedState_and_has_extra_state⟩

/-- Exactness produces one closed-state witness where the exact closure output
is `(K, Σ')` and `Σ'` contains content outside the maintained-kernel substate. -/
theorem closure_output_eq_kernel_closedState_and_closedState_has_extra_state
    (h : ExactFixedPoint P) :
    ∃ S : ExactClosedState.{u} P,
      S.closureOutput = (P.Kernel, S.closedState) ∧
        ∃ x : S.State, x ∈ S.closedState ∧ x ∉ S.kernelSubstate := by
  rcases h with ⟨S⟩
  exact ⟨S, S.closureOutput_eq_kernel_closedState_and_has_extra_state⟩

end ExactFixedPoint

/-- Failed projective closure of the maintained-kernel component: reproduction
only up to a nontrivial scalar.  This still talks about the kernel component
`P.Closure P.Kernel`, not the full closed state `Σ'`. -/
def ProjectivelyClosed (P : ReproductionProblem) : Prop :=
  ∃ c : Complex, c ≠ 1 ∧ P.Closure P.Kernel = fun z w => c * P.Kernel z w

/-- The primitive fixed point law rules out nontrivial projective closure. -/
def NonProjectiveExact (P : ReproductionProblem) : Prop :=
  ExactFixedPoint P ∧ ¬ ProjectivelyClosed P

namespace ExactClosedState

variable {P : ReproductionProblem}

/-- A concrete exact closed-state witness plus projective exclusion gives the
non-projective exactness package. -/
theorem toNonProjectiveExact (S : ExactClosedState P)
    (hnot : ¬ ProjectivelyClosed P) :
    NonProjectiveExact P :=
  ⟨S.toExactFixedPoint, hnot⟩

end ExactClosedState

namespace NonProjectiveExact

variable {P : ReproductionProblem}

/-- Non-projective exactness contains the primitive fixed-point law. -/
theorem exactFixedPoint (h : NonProjectiveExact P) : ExactFixedPoint P :=
  h.1

/-- Extract the selected exact closed-state witness from non-projective
exactness. -/
noncomputable def data (h : NonProjectiveExact P) : ExactClosedState P :=
  h.exactFixedPoint.data

/-- The selected non-projective exact witness preserves the maintained
kernel. -/
theorem data_maintainedKernel_eq (h : NonProjectiveExact P) :
    h.data.maintainedKernel = P.Kernel :=
  h.exactFixedPoint.data_maintainedKernel_eq

/-- The selected non-projective exact witness has the primitive
state-transform form `T_K(Σ) = (K, Σ')`. -/
theorem data_stateClosure_inputState_eq_kernel_closedState
    (h : NonProjectiveExact P) :
    h.data.stateClosure h.data.inputState = (P.Kernel, h.data.closedState) :=
  h.exactFixedPoint.data_stateClosure_inputState_eq_kernel_closedState

/-- The selected non-projective exact witness has pair output `(K, Σ')`. -/
theorem data_closureOutput_eq_kernel_closedState
    (h : NonProjectiveExact P) :
    h.data.closureOutput = (P.Kernel, h.data.closedState) :=
  h.exactFixedPoint.data_closureOutput_eq_kernel_closedState

/-- The selected non-projective exact witness keeps the maintained kernel as a
proper substate of the closed state. -/
theorem data_kernelSubstate_ssubset_closedState (h : NonProjectiveExact P) :
    h.data.kernelSubstate ⊂ h.data.closedState :=
  h.exactFixedPoint.data_kernelSubstate_ssubset_closedState

/-- The selected non-projective exact witness simultaneously has primitive
state-transform output `(K, Σ')` and strict maintained-kernel containment. -/
theorem data_stateClosure_inputState_eq_kernel_closedState_and_kernelProperSubstate
    (h : NonProjectiveExact P) :
    h.data.stateClosure h.data.inputState =
        (P.Kernel, h.data.closedState) ∧
      h.data.kernelSubstate ⊂ h.data.closedState :=
  h.exactFixedPoint.data_stateClosure_inputState_eq_kernel_closedState_and_kernelProperSubstate

/-- The selected non-projective exact witness does not identify the maintained
kernel with the whole closed state. -/
theorem data_kernelSubstate_ne_closedState (h : NonProjectiveExact P) :
    h.data.kernelSubstate ≠ h.data.closedState :=
  h.exactFixedPoint.data_kernelSubstate_ne_closedState

/-- The selected non-projective exact witness contains content outside the
maintained-kernel substate. -/
theorem data_has_extra_state (h : NonProjectiveExact P) :
    ∃ x : h.data.State,
      x ∈ h.data.closedState ∧ x ∉ h.data.kernelSubstate :=
  h.exactFixedPoint.data_has_extra_state

/-- The selected non-projective exact witness contains both the
maintained-kernel representative and a concrete extra representative outside
the maintained kernel. -/
theorem data_closedState_contains_kernel_and_extra
    (h : NonProjectiveExact P) :
    h.data.kernelPart ∈ h.data.closedState ∧
      h.data.extraState ∈ h.data.closedState ∧
        h.data.extraState ∉ h.data.kernelSubstate :=
  h.exactFixedPoint.data_closedState_contains_kernel_and_extra

/-- The selected non-projective exact witness simultaneously has primitive
state-transform output `(K, Σ')` and a concrete extra closed-state element. -/
theorem data_stateClosure_inputState_eq_kernel_closedState_and_has_extra_state
    (h : NonProjectiveExact P) :
    h.data.stateClosure h.data.inputState =
        (P.Kernel, h.data.closedState) ∧
      ∃ x : h.data.State,
        x ∈ h.data.closedState ∧ x ∉ h.data.kernelSubstate :=
  h.exactFixedPoint.data_stateClosure_inputState_eq_kernel_closedState_and_has_extra_state

/-- The selected non-projective exact witness simultaneously has pair output
`(K, Σ')` and strict maintained-kernel containment. -/
theorem data_closureOutput_eq_kernel_closedState_and_kernelProperSubstate
    (h : NonProjectiveExact P) :
    h.data.closureOutput = (P.Kernel, h.data.closedState) ∧
      h.data.kernelSubstate ⊂ h.data.closedState :=
  h.exactFixedPoint.data_closureOutput_eq_kernel_closedState_and_kernelProperSubstate

/-- The selected non-projective exact witness simultaneously has pair output
`(K, Σ')` and a concrete extra closed-state element. -/
theorem data_closureOutput_eq_kernel_closedState_and_has_extra_state
    (h : NonProjectiveExact P) :
    h.data.closureOutput = (P.Kernel, h.data.closedState) ∧
      ∃ x : h.data.State,
        x ∈ h.data.closedState ∧ x ∉ h.data.kernelSubstate :=
  h.exactFixedPoint.data_closureOutput_eq_kernel_closedState_and_has_extra_state

/-- Non-projective exactness preserves the maintained kernel component. -/
theorem closure_kernel_component_eq (h : NonProjectiveExact P) :
    P.Closure P.Kernel = P.Kernel :=
  h.exactFixedPoint.closure_kernel_component_eq

/-- Non-projective exactness has the primitive state-transform form
`T_K(Σ) = (K, Σ')`. -/
theorem stateClosure_inputState_eq_kernel_closedState (h : NonProjectiveExact P) :
    ∃ S : ExactClosedState P,
      S.stateClosure S.inputState = (P.Kernel, S.closedState) :=
  h.exactFixedPoint.stateClosure_inputState_eq_kernel_closedState

/-- Non-projective exactness carries a paper-facing pair output `(K, Σ')`. -/
theorem closure_output_eq_kernel_closedState (h : NonProjectiveExact P) :
    ∃ S : ExactClosedState P, S.closureOutput = (P.Kernel, S.closedState) :=
  h.exactFixedPoint.closure_output_eq_kernel_closedState

/-- Non-projective exactness starts from an input state containing the
maintained-kernel part. -/
theorem kernel_mem_inputState (h : NonProjectiveExact P) :
    ∃ S : ExactClosedState P, S.kernelPart ∈ S.inputState :=
  h.exactFixedPoint.kernel_mem_inputState

/-- Non-projective exactness keeps the maintained kernel as a proper substate
of the closed state. -/
theorem kernel_properSubstate (h : NonProjectiveExact P) :
    ∃ S : ExactClosedState P, S.kernelSubstate ⊂ S.closedState :=
  h.exactFixedPoint.kernel_properSubstate

/-- Non-projective exactness keeps the primitive state-transform output and
strict state containment on the same closed-state witness. -/
theorem stateClosure_inputState_eq_kernel_closedState_and_kernel_properSubstate
    (h : NonProjectiveExact P) :
    ∃ S : ExactClosedState P,
      S.stateClosure S.inputState = (P.Kernel, S.closedState) ∧
        S.kernelSubstate ⊂ S.closedState :=
  h.exactFixedPoint.stateClosure_inputState_eq_kernel_closedState_and_kernel_properSubstate

/-- Non-projective exactness keeps the exact pair output and strict state
containment on the same closed-state witness. -/
theorem closure_output_eq_kernel_closedState_and_kernel_properSubstate
    (h : NonProjectiveExact P) :
    ∃ S : ExactClosedState P,
      S.closureOutput = (P.Kernel, S.closedState) ∧
        S.kernelSubstate ⊂ S.closedState :=
  h.exactFixedPoint.closure_output_eq_kernel_closedState_and_kernel_properSubstate

/-- Non-projective exactness never identifies the maintained-kernel substate
with the whole closed state. -/
theorem kernel_does_not_exhaust_closedState (h : NonProjectiveExact P) :
    ∃ S : ExactClosedState P, S.kernelSubstate ≠ S.closedState :=
  h.exactFixedPoint.kernel_does_not_exhaust_closedState

/-- Non-projective exactness includes a concrete closed-state witness outside
the maintained-kernel substate. -/
theorem closedState_has_extra_state (h : NonProjectiveExact P) :
    ∃ S : ExactClosedState P,
      ∃ x : S.State, x ∈ S.closedState ∧ x ∉ S.kernelSubstate :=
  h.exactFixedPoint.closedState_has_extra_state

/-- Non-projective exactness keeps the primitive state-transform output and an
extra closed-state witness outside the maintained kernel on the same closed
state. -/
theorem stateClosure_inputState_eq_kernel_closedState_and_closedState_has_extra_state
    (h : NonProjectiveExact P) :
    ∃ S : ExactClosedState P,
      S.stateClosure S.inputState = (P.Kernel, S.closedState) ∧
        ∃ x : S.State, x ∈ S.closedState ∧ x ∉ S.kernelSubstate :=
  h.exactFixedPoint.stateClosure_inputState_eq_kernel_closedState_and_closedState_has_extra_state

/-- Non-projective exactness keeps the exact pair output and an extra
closed-state witness outside the maintained kernel on the same closed state. -/
theorem closure_output_eq_kernel_closedState_and_closedState_has_extra_state
    (h : NonProjectiveExact P) :
    ∃ S : ExactClosedState P,
      S.closureOutput = (P.Kernel, S.closedState) ∧
        ∃ x : S.State, x ∈ S.closedState ∧ x ∉ S.kernelSubstate :=
  h.exactFixedPoint.closure_output_eq_kernel_closedState_and_closedState_has_extra_state

/-- Non-projective exactness rules out nontrivial projective closure. -/
theorem not_projectivelyClosed (h : NonProjectiveExact P) :
    ¬ ProjectivelyClosed P :=
  h.2

end NonProjectiveExact

/-- A reproduction channel is one normalization route producing a candidate kernel.

The `exact` field says that the channel's normalized kernel closes back to the
problem kernel as the maintained-kernel component.
-/
structure ReproductionChannel (P : ReproductionProblem) where
  normalizedKernel : P.Point -> P.Point -> Complex
  exact : P.Closure normalizedKernel = P.Kernel

namespace ReproductionChannel

variable {P : ReproductionProblem} (C : ReproductionChannel P)

/-- A reproduction channel closes its normalized kernel to the problem kernel. -/
theorem closes_normalizedKernel :
    P.Closure C.normalizedKernel = P.Kernel :=
  C.exact

end ReproductionChannel

/-- A distinguished channel through which reproduction is forced to pass. -/
structure ChannelSelection (P : ReproductionProblem) where
  channel : ReproductionChannel P
  all_channels_eq : ∀ channel' : ReproductionChannel P, channel' = channel

namespace ChannelSelection

variable {P : ReproductionProblem} (S : ChannelSelection P)

/-- The selected channel closes its normalized kernel to the problem kernel. -/
theorem selectedChannel_exact :
    P.Closure S.channel.normalizedKernel = P.Kernel :=
  S.channel.closes_normalizedKernel

/-- Every reproduction channel agrees with the selected channel. -/
theorem allChannels_eq_selected (channel' : ReproductionChannel P) :
    channel' = S.channel :=
  S.all_channels_eq channel'

end ChannelSelection

/-- Reproduction-channel uniqueness. This is the formal target for FPL Theorem 8.2. -/
def ReproductionChannelUnique (P : ReproductionProblem) : Prop :=
  Nonempty (ChannelSelection P)

namespace ChannelSelection

variable {P : ReproductionProblem}

/-- A concrete channel selection gives the proposition-level uniqueness
package. -/
theorem toReproductionChannelUnique (S : ChannelSelection P) :
    ReproductionChannelUnique P :=
  ⟨S⟩

end ChannelSelection

namespace ReproductionChannelUnique

variable {P : ReproductionProblem}

/-- Extract the channel-selection data from reproduction-channel uniqueness. -/
noncomputable def selection (h : ReproductionChannelUnique P) :
    ChannelSelection P :=
  Classical.choice h

/-- The unique selected reproduction channel. -/
noncomputable def selectedChannel (h : ReproductionChannelUnique P) :
    ReproductionChannel P :=
  (h.selection).channel

/-- Every reproduction channel agrees with the selected channel. -/
theorem allChannels_eq_selected
    (h : ReproductionChannelUnique P) (channel' : ReproductionChannel P) :
    channel' = h.selectedChannel :=
  (h.selection).allChannels_eq_selected channel'

/-- The selected channel closes its normalized kernel to the problem kernel. -/
theorem selectedChannel_exact (h : ReproductionChannelUnique P) :
    P.Closure h.selectedChannel.normalizedKernel = P.Kernel :=
  (h.selection).selectedChannel_exact

end ReproductionChannelUnique

end Drk
