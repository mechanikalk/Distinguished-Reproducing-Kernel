import Drk.Papers.NoFreeParameters.ActualGeneratedCarrier

/-!
A finite observable bridge into complex selection. An arbitrary actual
kernel output need not agree with the constructed pullback away from its
first label jets. It suffices to calculate the m² derivatives obtained by
evaluating at half-radius coordinate vectors and varying a coordinate-vector label.
Exact return identifies those derivatives with the maintained kernel's
derivatives, and the resulting matrix entries give QᴴQ = I.

The probe law remains an explicit calculation to supply for another action.
It is proved here for the existing constructor by reducing its actual output.
No constructor identity, whole-section action, covariance, or full-datum
classification is assumed or concluded. Unit-anchor and trace certificates
remain visible in the exact-dimension theorem.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.ActualReturnJetCoverage

open Drk.DRK KernelJetCarrier CommutatorSelection

local instance : NormedSpace ℝ ℂ := NormedSpace.restrictScalars ℝ ℂ ℂ

/-- A coordinate label direction. -/
-- Review role: SUPPORT | ActualReturnJetCoverage.basisVector
def basisVector (m : ℕ) (i : Fin m) : GlobalReturnSelection.Coordinate m :=
  Pi.single i 1

/-- Evaluation probes lie strictly inside the noncompact chart as well. -/
-- Review role: SUPPORT | ActualReturnJetCoverage.probe
def probe (m : ℕ) (j : Fin m) : GlobalReturnSelection.Coordinate m :=
  (2 : ℂ)⁻¹ • basisVector m j

/-- The evaluation probes are genuine interior points for every dimension. -/
-- Review role: SUPPORT | ActualReturnJetCoverage.probe_in_ball
theorem probe_in_ball (m : ℕ) (j : Fin m) :
    ∑ i, Complex.normSq (probe m j i) < 1 := by
  norm_num [probe, basisVector, Pi.single_apply, apply_ite, Complex.normSq]

/-- These are m² first-label derivatives of a literal kernel output. The
matrix acts only in the calculated derivative values, not in the definition
of the output function. Higher-order kernel terms remain unrestricted. -/
-- Review role: SUPPORT | ActualReturnJetCoverage.BasisJetLaw
def BasisJetLaw (m p : ℕ) (R : Matrix (Fin m) (Fin m) ℂ)
    (k : GlobalReturnSelection.Kernel m) : Prop :=
  ∀ i j : Fin m,
    HasDerivAt (fun t : ℝ => k (probe m j) (t • basisVector m i))
      (jet p (R.mulVec (basisVector m i)) (R.mulVec (probe m j))) 0

/-- Terms whose tested first derivatives vanish need not agree with the
constructed action. They leave the finite selection certificate unchanged. -/
-- Review role: BRIDGE | ActualReturnJetCoverage.basis_jet_law_add_flat
theorem basis_jet_law_add_flat (m p : ℕ) (R : Matrix (Fin m) (Fin m) ℂ)
    (k remainder : GlobalReturnSelection.Kernel m)
    (hk : BasisJetLaw m p R k)
    (hflat : ∀ i j : Fin m,
      HasDerivAt (fun t : ℝ => remainder (probe m j) (t • basisVector m i)) 0 0) :
    BasisJetLaw m p R (k + remainder) := by
  intro i j
  simpa only [Pi.add_apply, add_zero] using (hk i j).add (hflat i j)

/-- The finite first-jet probes recover every Gram-matrix entry. No global
pullback equation or separate metric-preservation hypothesis is needed. -/
-- Review role: BRIDGE | ActualReturnJetCoverage.unitary_of_exact_basis_jets
theorem unitary_of_exact_basis_jets (compact : Bool) (m p : ℕ) (hp : p ≠ 0)
    (R : Matrix (Fin m) (Fin m) ℂ) (k : GlobalReturnSelection.Kernel m)
    (hk : k = kernel compact p) (hjets : BasisJetLaw m p R k) :
    R.conjTranspose * R = 1 := by
  subst k
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  ext i j
  have hj := (hjets i j).unique
    (kernel_first_derivative compact p (probe m j) (basisVector m i))
  have ho := mul_left_cancel₀ hpC hj
  have he : (2 : ℂ)⁻¹ * (R.conjTranspose * R) i j = (2 : ℂ)⁻¹ * (1 : Matrix _ _ ℂ) i j := by
    simpa [overlap, probe, basisVector, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.mulVec_smul, Matrix.mulVec_single_one, Matrix.one_apply,
      Pi.single_apply, Finset.mul_sum, mul_assoc, mul_comm, mul_left_comm, eq_comm] using ho
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ)⁻¹ ≠ 0) he

/-- Exactness of any proposal's actual output supplies the kernel equality.
Only the computed basis-jet law ties its output to the same pair generator. -/
-- Review role: BRIDGE | ActualReturnJetCoverage.quadratic_of_actual_output_basis_jets
theorem quadratic_of_actual_output_basis_jets
    (compact : Bool) (m : ℕ) {State : Type*}
    (P : ClosureProposal (GlobalReturnSelection.Kernel m) State)
    (hkernel : P.kernel = kernel compact (m + 1))
    (u v : GlobalReturnSelection.Coordinate m)
    {s t t' : State} {k : GlobalReturnSelection.Kernel m}
    (hout : P.action s = some (k, t)) (hexact : P.ExactReturn s t')
    (hjets : BasisJetLaw m (m + 1) (tangentGenerator u v) k) :
    tangentGenerator u v * tangentGenerator u v = (-1 : ℂ) • 1 := by
  have hk : k = kernel compact (m + 1) :=
    (congrArg Prod.fst (Option.some.inj (hout.symm.trans hexact))).trans hkernel
  have hU := unitary_of_exact_basis_jets compact m (m + 1) (by omega)
    (tangentGenerator u v) k hk hjets
  rw [KernelJetGenerator.tangentGenerator_skew, neg_mul] at hU
  simpa using congrArg Neg.neg hU

/-- The same finite observed output bounds the full ambient dimension,
before either lower-dimensional exclusion is supplied. -/
-- Review role: MAIN | ActualReturnJetCoverage.dimension_le_two_of_actual_output_basis_jets
theorem dimension_le_two_of_actual_output_basis_jets
    (compact : Bool) (m : ℕ) {State : Type*}
    (P : ClosureProposal (GlobalReturnSelection.Kernel m) State)
    (hkernel : P.kernel = kernel compact (m + 1))
    (u v : GlobalReturnSelection.Coordinate m)
    {s t t' : State} {k : GlobalReturnSelection.Kernel m}
    (hout : P.action s = some (k, t)) (hexact : P.ExactReturn s t')
    (hjets : BasisJetLaw m (m + 1) (tangentGenerator u v) k) : m ≤ 2 := by
  simpa using QuadraticCommutatorSelection.dimension_le_two u v (-1) (by norm_num)
    (quadratic_of_actual_output_basis_jets compact m P hkernel u v hout hexact hjets)

/-- Selection needs the finite calculated output probes, not equality of
the arbitrary action with GlobalReturnSelection.proposal. The explicit
unit and trace certificates exclude dimensions zero and one. -/
-- Review role: MAIN | ActualReturnJetCoverage.dimension_two_of_actual_output_basis_jets
theorem dimension_two_of_actual_output_basis_jets
    (compact : Bool) (m : ℕ) {State : Type*}
    (P : ClosureProposal (GlobalReturnSelection.Kernel m) State)
    (hkernel : P.kernel = kernel compact (m + 1))
    (u v : GlobalReturnSelection.Coordinate m)
    {s t t' : State} {k : GlobalReturnSelection.Kernel m}
    (hout : P.action s = some (k, t)) (hexact : P.ExactReturn s t')
    (hjets : BasisJetLaw m (m + 1) (tangentGenerator u v) k)
    (hu : ∑ i, Complex.normSq (u i) = 1)
    (htrace : (tangentGenerator u v).trace = 0) : m = 2 := by
  exact QuadraticCommutatorSelection.dimension_eq_two_of_trace_zero
    (QuadraticCommutatorSelection.dimension_pos_of_unit_anchor u hu) u v (-1)
    (by norm_num)
    (quadratic_of_actual_output_basis_jets compact m P hkernel u v hout hexact hjets)
    htrace

/-- Every higher-dimensional exact event disagrees with the proposed Q-law
on at least one of the finite actual-output derivative probes. This is the
specific calculation a new coverage argument must address. -/
-- Review role: MAIN | ActualReturnJetCoverage.higher_dimension_actual_output_probe_failure
theorem higher_dimension_actual_output_probe_failure
    (compact : Bool) (m : ℕ) (hm : 2 < m) {State : Type*}
    (P : ClosureProposal (GlobalReturnSelection.Kernel m) State)
    (hkernel : P.kernel = kernel compact (m + 1))
    (u v : GlobalReturnSelection.Coordinate m)
    {s t t' : State} {k : GlobalReturnSelection.Kernel m}
    (hout : P.action s = some (k, t)) (hexact : P.ExactReturn s t') :
    ∃ i j : Fin m,
      ¬ HasDerivAt (fun τ : ℝ => k (probe m j) (τ • basisVector m i))
        (jet (m + 1) ((tangentGenerator u v).mulVec (basisVector m i))
          ((tangentGenerator u v).mulVec (probe m j))) 0 := by
  have hnot : ¬ BasisJetLaw m (m + 1) (tangentGenerator u v) k := by
    intro hjets
    have hle := dimension_le_two_of_actual_output_basis_jets
      compact m P hkernel u v hout hexact hjets
    omega
  simpa only [BasisJetLaw, not_forall] using hnot

/-- The existing constructor supplies the finite derivative certificate by
calculation of its returned kernel. No exactness, dimension restriction, or
matrix identity is required to calculate these probes. -/
-- Review role: BRIDGE | ActualReturnJetCoverage.constructed_output_basis_jets
theorem constructed_output_basis_jets
    (compact : Bool) (m : ℕ) {State : Type*}
    (u v : GlobalReturnSelection.Coordinate m)
    (kernelIn : State → GlobalReturnSelection.Kernel m) {s : State}
    (hcarry : kernelIn s = kernel compact (m + 1)) :
    BasisJetLaw m (m + 1) (tangentGenerator u v)
      (GlobalReturnSelection.returnedKernel m u v kernelIn s) := by
  intro i j
  simpa only [GlobalReturnSelection.returnedKernel, hcarry, Matrix.mulVec_smul] using
    kernel_first_derivative compact (m + 1)
      ((tangentGenerator u v).mulVec (probe m j))
      ((tangentGenerator u v).mulVec (basisVector m i))

end Drk.FPL.ActualReturnJetCoverage
