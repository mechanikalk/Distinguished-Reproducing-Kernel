import HilbertPolya.NativeHeatBoost
import HilbertPolya.MatchedHistoryTransport
import HilbertPolya.CompactCubicCoherentSymbols
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
The half-offset number observable on the existing polynomial core, with its
actual quarter pullback and four-component histories. Its diagonal modes are
retained by reproduction with eigenvalues m+1/2, independently of any scalar
trace readout. The finite compact example at the end uses actual cubic kernel
sections satisfying the full Specification; its scalar trace cancels while
the corresponding readout operator remains invertible.

Arbitrary noncompact monomials are used only in the existing polynomial core.
They are not silently declared to be finite kernel-span content. No boost
condition, transform, or arithmetic-zero-to-eigenvector premise is added.
The power readout is an algebraic automorphism on this core and on all four
history slots, with the opposite exponent as inverse. This makes no boundedness
or domain assertion about a completed Hilbert space.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace HilbertPolya.ShiftedNumberMatching

open HilbertPolya.ReturnDilationCompatibility HilbertPolya.FourSlotHistory
open HilbertPolya.MatchedHistoryTransport

def numberValue (p : ℕ × ℕ) : ℂ := ((p.1 + p.2 + 1 : ℕ) : ℂ) / 2

/-- L=(N+1)/2 on the same native monomial core as the actual return. -/
def shiftedNumber : Core →ₗ[ℂ] Core :=
  Finsupp.linearCombination ℂ (fun p => numberValue p • basis p.1 p.2)

theorem shiftedNumber_basis (m n : ℕ) :
    shiftedNumber (basis m n) = numberValue (m,n) • basis m n := by
  simp [shiftedNumber, basis, Finsupp.linearCombination_single]

/-- Exact relation to the energy already used by the native heat readout. -/
theorem shiftedNumber_native_energy :
    shiftedNumber = (1 / 2 : ℂ) • (NativeHeatBoost.energy - LinearMap.id) := by
  apply Finsupp.lhom_ext
  intro p c
  rcases p with ⟨m,n⟩
  ext q
  simp [shiftedNumber, numberValue, NativeHeatBoost.energy, basis,
    Finsupp.linearCombination_single, Finsupp.single_apply]
  split_ifs <;> ring

theorem return_shiftedNumber :
    returnMap.comp shiftedNumber = shiftedNumber.comp returnMap := by
  apply Finsupp.lhom_ext
  intro p c
  rcases p with ⟨m,n⟩
  ext q
  simp [shiftedNumber, numberValue, returnMap, basis,
    Finsupp.linearCombination_single, Finsupp.single_apply]
  split_ifs <;> ring

theorem shiftedNumber_coefficient (f : Core) (p : ℕ × ℕ) :
    shiftedNumber f p = numberValue p * f p := by
  induction f using Finsupp.induction with
  | zero => simp
  | @single_add q c f _ _ ih =>
    rw [map_add, Finsupp.add_apply, ih]
    simp [shiftedNumber, basis, Finsupp.linearCombination_single, Finsupp.single_apply]
    split_ifs with h
    · subst q; ring
    · ring

private theorem numberValue_ne_zero (p : ℕ × ℕ) : numberValue p ≠ 0 := by
  apply div_ne_zero
  · exact_mod_cast (show p.1 + p.2 + 1 ≠ 0 by omega)
  · norm_num

/-- A scalar cancellation never creates a zero vector of this number operator. -/
theorem shiftedNumber_eq_zero_iff (f : Core) : shiftedNumber f = 0 ↔ f = 0 := by
  constructor
  · intro h
    ext p
    have hp := congrArg (fun v : Core => v p) h
    dsimp only at hp
    rw [shiftedNumber_coefficient] at hp
    exact (mul_eq_zero.mp hp).resolve_left (numberValue_ne_zero p)
  · rintro rfl
    exact map_zero _

private theorem return_fourth (f : Core) :
    returnMap (returnMap (returnMap (returnMap f))) = f := by
  have ht (g : Core) : returnMap (returnMap g) = halfReturn g :=
    LinearMap.congr_fun return_twice g
  rw [ht, ht]
  exact LinearMap.congr_fun halfReturn_twice f

/-- Each diagonal mode has the actual alternating return phase and the
corresponding positive half-offset number eigenvalue. -/
theorem diagonal_mode (m : ℕ) :
    returnMap (basis m m) = (-1 : ℂ)^m • basis m m ∧
      shiftedNumber (basis m m) = ((m : ℂ) + 1/2) • basis m m := by
  constructor
  · simp [returnMap, basis, Finsupp.linearCombination_single]
  · rw [shiftedNumber_basis]
    congr 1
    simp only [numberValue, Nat.cast_add, Nat.cast_one]
    ring

/-- The native history retains every diagonal mode, including the negative
one-event return modes, and transports this SAME number eigenvalue. -/
theorem diagonal_mode_full_history (m : ℕ) :
    history returnMap (basis m m) ≠ 0 ∧
      advance returnMap (history returnMap (basis m m)) = history returnMap (basis m m) ∧
      lift returnMap shiftedNumber (history returnMap (basis m m)) =
        ((m : ℂ) + 1/2) • history returnMap (basis m m) := by
  refine ⟨?_, (history_fixed_iff _ _).2 (return_fourth _), ?_⟩
  · apply (history_ne_zero_iff _ _).2
    intro h
    have hp := congrArg (fun f : Core => f (m,m)) h
    norm_num [basis] at hp
  · exact (history_eigenmatching_iff _ _ return_fourth _ _).2 (diagonal_mode m).2

/-- The exact eigenmatching condition on a consistent reproduced history is
the coefficientwise number equation, not vanishing of a scalar signed sum. -/
theorem history_eigenmatching_coefficients (f : Core) (lambda : ℂ) :
    lift returnMap shiftedNumber (history returnMap f) = lambda • history returnMap f ↔
      ∀ p, (numberValue p - lambda) * f p = 0 := by
  rw [history_eigenmatching_iff _ _ return_fourth]
  constructor
  · intro h p
    have hp := congrArg (fun v : Core => v p) h
    dsimp only at hp
    rw [shiftedNumber_coefficient] at hp
    change numberValue p * f p = lambda * f p at hp
    linear_combination hp
  · intro h
    ext p
    rw [shiftedNumber_coefficient]
    change numberValue p * f p = lambda * f p
    linear_combination h p

theorem history_number_zero_iff (f : Core) :
    lift returnMap shiftedNumber (history returnMap f) = 0 ↔ f = 0 := by
  have h := history_eigenmatching_iff returnMap shiftedNumber return_fourth 0 f
  simp only [zero_smul] at h
  exact h.trans (shiftedNumber_eq_zero_iff f)

/-- Complex-power weighting of the SAME positive native half-offset numbers. -/
def numberReadout (s : ℂ) : Core →ₗ[ℂ] Core :=
  Finsupp.linearCombination ℂ (fun p => (numberValue p)^(-s) • basis p.1 p.2)

theorem numberReadout_coefficient (s : ℂ) (f : Core) (p : ℕ × ℕ) :
    numberReadout s f p = (numberValue p)^(-s) * f p := by
  induction f using Finsupp.induction with
  | zero => simp
  | @single_add q c f _ _ ih =>
    rw [map_add, Finsupp.add_apply, ih]
    simp [numberReadout, basis, Finsupp.linearCombination_single, Finsupp.single_apply]
    split_ifs with h
    · subst q; ring
    · ring

/-- No complex exponent makes this native readout acquire a kernel. This
statement concerns the actual weighted operator, not its scalar trace. -/
theorem numberReadout_eq_zero_iff (s : ℂ) (f : Core) :
    numberReadout s f = 0 ↔ f = 0 := by
  constructor
  · intro h
    ext p
    have hp := congrArg (fun v : Core => v p) h
    dsimp only at hp
    rw [numberReadout_coefficient] at hp
    exact (mul_eq_zero.mp hp).resolve_left
      (Complex.cpow_ne_zero_iff.mpr (Or.inl (numberValue_ne_zero p)))
  · rintro rfl
    exact map_zero _

/-- Opposite complex exponents give an explicit left inverse on finite-support
sections; every positive number weight is nonzero. -/
theorem numberReadout_neg_comp (s : ℂ) :
    (numberReadout (-s)).comp (numberReadout s) = LinearMap.id := by
  ext f p
  simp only [LinearMap.comp_apply, numberReadout_coefficient,
    LinearMap.id_apply, neg_neg]
  rw [← mul_assoc, ← Complex.cpow_add _ _ (numberValue_ne_zero p)]
  simp

/-- The same explicit inverse is also a right inverse. -/
theorem numberReadout_comp_neg (s : ℂ) :
    (numberReadout s).comp (numberReadout (-s)) = LinearMap.id := by
  simpa only [neg_neg] using numberReadout_neg_comp (-s)

/-- Algebraic equivalence of the polynomial core for every complex exponent.
The inverse is exactly `numberReadout (-s)`, without a completion or boundedness
claim. -/
def numberReadoutEquiv (s : ℂ) : Core ≃ₗ[ℂ] Core :=
  { numberReadout s with
    invFun := numberReadout (-s)
    left_inv := fun f => LinearMap.congr_fun (numberReadout_neg_comp s) f
    right_inv := fun f => LinearMap.congr_fun (numberReadout_comp_neg s) f }

theorem numberReadout_bijective (s : ℂ) : Function.Bijective (numberReadout s) :=
  (numberReadoutEquiv s).bijective

theorem return_numberReadout (s : ℂ) :
    returnMap.comp (numberReadout s) = (numberReadout s).comp returnMap := by
  apply Finsupp.lhom_ext
  intro p c
  rcases p with ⟨m,n⟩
  have hmn : numberValue (n,m) = numberValue (m,n) := by
    change (((n + m + 1 : ℕ) : ℂ) / 2) = (((m + n + 1 : ℕ) : ℂ) / 2)
    rw [Nat.add_comm n m]
  ext q
  simp [numberReadout, returnMap, basis, hmn,
    Finsupp.linearCombination_single, Finsupp.single_apply]
  split_ifs <;> ring

/-- Full four-frame matching retains that injectivity for every complex
readout exponent. No value of a scalar sum enters this equivalence. -/
theorem history_readout_zero_iff (s : ℂ) (f : Core) :
    lift returnMap (numberReadout s) (history returnMap f) = 0 ↔ f = 0 := by
  have h := history_eigenmatching_iff returnMap (numberReadout s) return_fourth 0 f
  simp only [zero_smul] at h
  exact h.trans (numberReadout_eq_zero_iff s f)

/-- The negative-exponent history readout inverts the positive-exponent
readout on ALL four-slot histories, including histories not yet matched. -/
theorem historyReadout_neg_comp (s : ℂ) :
    (lift returnMap (numberReadout (-s))).comp
      (lift returnMap (numberReadout s)) = LinearMap.id := by
  rw [← lift_comp _ _ _ return_fourth, numberReadout_neg_comp,
    lift_id _ return_fourth]

theorem historyReadout_comp_neg (s : ℂ) :
    (lift returnMap (numberReadout s)).comp
      (lift returnMap (numberReadout (-s))) = LinearMap.id := by
  simpa only [neg_neg] using historyReadout_neg_comp (-s)

/-- Explicit algebraic automorphism of the entire four-slot history carrier. -/
def historyReadoutEquiv (s : ℂ) : History Core ≃ₗ[ℂ] History Core :=
  { lift returnMap (numberReadout s) with
    invFun := lift returnMap (numberReadout (-s))
    left_inv := fun x => LinearMap.congr_fun (historyReadout_neg_comp s) x
    right_inv := fun x => LinearMap.congr_fun (historyReadout_comp_neg s) x }

theorem historyReadout_bijective (s : ℂ) :
    Function.Bijective (lift returnMap (numberReadout s)) :=
  (historyReadoutEquiv s).bijective

/-- The readout both preserves and reflects four-link reproductive matching.
Applying the same theorem at `-s` gives preservation by its explicit inverse. -/
theorem history_readout_matching_iff (s : ℂ) (x : History Core) :
    advance returnMap (lift returnMap (numberReadout s) x) =
      lift returnMap (numberReadout s) x ↔ advance returnMap x = x := by
  rw [advance_lift _ _ return_fourth]
  exact (historyReadout_bijective s).injective.eq_iff

/-- Every matched history has a unique matched preimage, supplied explicitly
by the opposite-exponent readout. -/
theorem history_readout_unique_matched_preimage (s : ℂ) (x : History Core)
    (hx : advance returnMap x = x) :
    ∃! y : History Core, advance returnMap y = y ∧
      lift returnMap (numberReadout s) y = x := by
  refine ⟨lift returnMap (numberReadout (-s)) x, ?_, ?_⟩
  · exact ⟨(history_readout_matching_iff (-s) x).mpr hx,
      LinearMap.congr_fun (historyReadout_comp_neg s) x⟩
  · intro y hy
    apply (historyReadout_bijective s).injective
    exact hy.2.trans (LinearMap.congr_fun (historyReadout_comp_neg s) x).symm

open Matrix Drk.FPL.CompactCubicSections Drk.FPL.KernelJetCarrier
open Drk.FPL.GlobalReturnSuccessor Drk.FPL.IntrinsicPhaseSuccessor
open Drk.FPL.ReproductiveSpecificationSymmetry
open HilbertPolya.NativeReturnResolvent HilbertPolya.NativeCoherentMatching

/-- Explicit coefficient injection for degree zero plus the four degree-three
monomials. These five actual sections lie in the complete cubic kernel span. -/
def packetCoefficients (c : Fin 5 → ℂ) : Fin 10 → ℂ :=
  ![c 0, 0, 0, c 1, 0, 0, c 2, 0, c 3, c 4]

def packetSection (c : Fin 5 → ℂ) : sectionSpan true :=
  ⟨synthesis (packetCoefficients c), by
    change synthesis (packetCoefficients c) ∈
      Submodule.span ℂ (Set.range (kernelSection true 3))
    rw [kernel_sections_span_eq]
    exact ⟨packetCoefficients c, rfl⟩⟩

theorem packetSection_injective : Function.Injective packetSection := by
  intro c d h
  have he := synthesis_injective (congrArg Subtype.val h)
  ext i
  fin_cases i
  · exact congrFun he 0
  · exact congrFun he 3
  · exact congrFun he 6
  · exact congrFun he 8
  · exact congrFun he 9

def packetMode (i : Fin 5) : sectionSpan true := packetSection (Pi.single i 1)

def compactPacket : State true (Fin 5) :=
  ⟨kernel true 3, 1, ![1,0], packetMode⟩

/-- This packet obeys every clause of the existing full reproductive rule. -/
theorem compactPacket_specification :
    Specification compactPacket
      (gluedKernel true (Fin 5) compactPacket,
        (gluedProposal true (Fin 5)).successor compactPacket) := by
  apply actual_output_satisfies
  refine ⟨rfl, ?_, ?_⟩
  · norm_num [compactPacket]
  · norm_num [compactPacket, Fin.sum_univ_two]

/-- Literal section evaluation ties the five coefficient entries to actual
functions; the four cubic entries are all transported, not discarded. -/
theorem packetSection_evaluation (c : Fin 5 → ℂ)
    (z : Drk.FPL.CompactCubicSections.Vec) :
    (packetSection c : Section) z =
      c 0 + c 1 * z 0 ^ 3 + c 2 * z 0 ^ 2 * z 1 +
        c 3 * z 0 * z 1 ^ 2 + c 4 * z 1 ^ 3 := by
  simp [packetSection, packetCoefficients, synthesis_apply, monomial,
    firstDegree, secondDegree, Fin.sum_univ_succ]
  ring

def packetReturn (c : Fin 5 → ℂ) : Fin 5 → ℂ :=
  ![c 0, c 4, -c 3, c 2, -c 1]

/-- The actual generated return acts on precisely this five-section carrier. -/
theorem packetSection_return (c : Fin 5 → ℂ) :
    returnOperator compactPacket (packetSection c) = packetSection (packetReturn c) := by
  apply Subtype.ext
  funext z
  change (packetSection c : Section) ((stateGenerator compactPacket).conjTranspose.mulVec z) = _
  have hQ : stateGenerator compactPacket = !![0,1;-1,0] := seed_generator true
  rw [hQ, packetSection_evaluation, packetSection_evaluation]
  simp [packetReturn, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
    Fin.sum_univ_two]
  ring

/-- The positive number weights on the same five native polynomial sections. -/
def packetNumber : Matrix (Fin 5) (Fin 5) ℂ := Matrix.diagonal ![1/2, 2, 2, 2, 2]

def packetCore (c : Fin 5 → ℂ) : Core :=
  c 0 • basis 0 0 + c 1 • basis 3 0 + c 2 • basis 2 1 +
    c 3 • basis 1 2 + c 4 • basis 0 3

/-- The finite full-rule packet and native number calculation have the SAME
pointwise section values, not just matching dimensions. -/
theorem packetCore_evaluation (c : Fin 5 → ℂ)
    (z : Drk.FPL.CompactCubicSections.Vec) :
    evaluate (packetCore c) (z 0, z 1) = (packetSection c : Section) z := by
  rw [packetSection_evaluation]
  simp [packetCore, evaluate, basis, Finsupp.linearCombination_single,
    ReturnMatchingReadout.monomial]
  ring

theorem packetCore_number (c : Fin 5 → ℂ) :
    shiftedNumber (packetCore c) = packetCore (packetNumber.mulVec c) := by
  simp [packetCore, shiftedNumber_basis, numberValue, packetNumber,
    Matrix.mulVec, dotProduct, Matrix.diagonal]
  module

def packetReadout (s : ℂ) : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.diagonal ![(1/2 : ℂ)^(-s), (2 : ℂ)^(-s), (2 : ℂ)^(-s),
    (2 : ℂ)^(-s), (2 : ℂ)^(-s)]

/-- The five-section readout is exactly the restriction of the SAME complex
power number observable; there is no independently chosen evaluator. -/
theorem packetCore_readout (s : ℂ) (c : Fin 5 → ℂ) :
    numberReadout s (packetCore c) = packetCore ((packetReadout s).mulVec c) := by
  have hb (m n : ℕ) : numberReadout s (basis m n) =
      (numberValue (m,n))^(-s) • basis m n := by
    simp [numberReadout, basis, Finsupp.linearCombination_single]
  simp only [packetCore, map_add, map_smul, hb]
  norm_num [numberValue, packetReadout, Matrix.mulVec, dotProduct, Matrix.diagonal,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]
  module

theorem packetReadout_trace_det (s : ℂ) :
    (packetReadout s).trace = (1/2 : ℂ)^(-s) + 4 * (2 : ℂ)^(-s) ∧
      (packetReadout s).det = (1/2 : ℂ)^(-s) * ((2 : ℂ)^(-s))^4 ∧
      (packetReadout s).det ≠ 0 := by
  have hhalf : (1/2 : ℂ)^(-s) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num))
  have htwo : (2 : ℂ)^(-s) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num))
  have hd : (packetReadout s).det = (1/2 : ℂ)^(-s) * ((2 : ℂ)^(-s))^4 := by
    rw [packetReadout, Matrix.det_diagonal]
    simp [Fin.prod_univ_succ]
    ring
  refine ⟨?_, hd, ?_⟩
  · simp [packetReadout, Matrix.trace, Fin.sum_univ_succ]
    ring
  · rw [hd]
    exact mul_ne_zero hhalf (pow_ne_zero _ htwo)

/-- The full-rule packet transports this readout for every complex exponent. -/
theorem packetReadout_return (s : ℂ) (c : Fin 5 → ℂ) :
    returnOperator compactPacket (packetSection ((packetReadout s).mulVec c)) =
      packetSection ((packetReadout s).mulVec (packetReturn c)) := by
  rw [packetSection_return]
  congr 1
  ext i
  fin_cases i <;>
    simp [packetReturn, packetReadout, Matrix.mulVec, dotProduct, Matrix.diagonal]

/-- Exact complex readout values at which the five scalar contributions
cancel. No arithmetic zero or logarithmic parameter is assumed here. -/
def cancellationReadout : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.diagonal ![2 * Complex.I, -Complex.I/2, -Complex.I/2,
    -Complex.I/2, -Complex.I/2]

theorem actual_packet_trace_cancellation :
    cancellationReadout.trace = 0 ∧ cancellationReadout.det = Complex.I / 8 ∧
      cancellationReadout.det ≠ 0 := by
  have hd : cancellationReadout.det = Complex.I / 8 := by
    rw [cancellationReadout, Matrix.det_diagonal]
    norm_num [Fin.prod_univ_succ, Complex.I_sq, Complex.I_pow_four]
    ring_nf
    norm_num [Complex.I_pow_eq_pow_mod, Complex.I_sq, Complex.I_pow_four]
  refine ⟨?_, hd, ?_⟩
  · simp [cancellationReadout, Matrix.trace, Fin.sum_univ_succ]
    ring
  · rw [hd]
    exact div_ne_zero Complex.I_ne_zero (by norm_num)

/-- Scalar cancellation is compatible with the whole calculated return:
the readout intertwines on every one of these actual retained sections. -/
theorem cancellationReadout_return (c : Fin 5 → ℂ) :
    returnOperator compactPacket (packetSection (cancellationReadout.mulVec c)) =
      packetSection (cancellationReadout.mulVec (packetReturn c)) := by
  rw [packetSection_return]
  congr 1
  ext i
  fin_cases i <;>
    simp [packetReturn, cancellationReadout, Matrix.mulVec, dotProduct,
      Matrix.diagonal]

end HilbertPolya.ShiftedNumberMatching
