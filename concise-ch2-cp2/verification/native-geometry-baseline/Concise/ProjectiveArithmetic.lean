import Concise.SignedCarrier
import Concise.ProjectiveConstruction
import Concise.IncidenceCoordinates
import Concise.IncidenceNegSubCoordinates
import Concise.IncidenceValidityBase

/-!
Arithmetic recovered by framed incidence in the projective extension of the
actual noncompact Hermitian carrier. The calibrated frame is an explicit choice,
not a consequence of a distinguished line and its complementary plane.

An expression distinguishes point joins from line meets. `Valid` requires every
leaf and every intermediate cross product to be nonzero; no degenerate join is
replaced by an arbitrary point. A general scaling theorem makes the constructions
independent of nonzero homogeneous representatives. The arithmetic recipes use
only the frame and incidence operations, and field arithmetic appears in their
coordinate comparison theorems. Addition, multiplication, negation and subtraction coordinates now
follow from computed finite coefficient certificates and proved interpretation
semantics, rather than a separate expansion of these identities.

This is geometric recovery in the existing complex-field model, not elimination
of its arithmetic or logical foundations. The noncompact interior is not closed
under these constructions: the frame includes ideal and exterior points, and
intermediate constructions use the full projective extension. The signed-form
comparisons below retain this distinction explicitly.
-/

noncomputable section
namespace Concise.ProjectiveArithmetic

open Matrix
open scoped BigOperators

open Construction

/-- The exact incidence coordinates follow through the accepted finite
coefficient certificate and its proved signed-polynomial interpretation. -/
theorem add_coordinates (a b : ℂ) :
    eval (coordinates a b) addConstruction = numberPoint (a + b) :=
  IncidenceCoordinates.addition_of_accepted a b
    IncidenceCertificateCore.additionCertificate IncidenceCertificateCore.addition_accepted

theorem neg_coordinates (a b : ℂ) :
    eval (coordinates a b) negConstruction = numberPoint (-a) :=
  IncidenceNegSubCoordinates.negation_of_accepted a b
    IncidenceNegSubCore.negationCertificate IncidenceNegSubCore.negation_accepted

theorem sub_coordinates (a b : ℂ) :
    eval (coordinates a b) subConstruction = numberPoint (a - b) :=
  IncidenceNegSubCoordinates.subtraction_of_accepted a b
    IncidenceNegSubCore.subtractionCertificate IncidenceNegSubCore.subtraction_accepted

theorem mul_coordinates (a b : ℂ) :
    eval (coordinates a b) mulConstruction = numberPoint (a * b) :=
  IncidenceCoordinates.multiplication_of_accepted a b
    IncidenceCertificateCore.multiplicationCertificate IncidenceCertificateCore.multiplication_accepted

/-- Finite points of the calibrated number line, with arbitrary nonzero scale. -/
def Number := {p : H // p 0 ≠ 0 ∧ p 2 = 0}

/-- Affine readout is a comparison map, not the definition of an operation. -/
def readout (p : Number) : ℂ := p.val 1 / p.val 0

theorem number_nonzero (p : Number) : p.val ≠ 0 := by
  intro h
  exact p.property.1 (congrFun h 0)

theorem number_equivalent (p : Number) : Equivalent (numberPoint (readout p)) p.val := by
  refine ⟨p.val 0, p.property.1, ?_⟩
  ext i
  fin_cases i
  · simp [numberPoint]
  · simp [numberPoint, readout, Pi.smul_apply, smul_eq_mul,
      mul_div_cancel₀, p.property.1]
  · simp [numberPoint, p.property.2]

theorem finite_of_equivalent {a : ℂ} {p : H} (h : Equivalent (numberPoint a) p) :
    p 0 ≠ 0 ∧ p 2 = 0 := by
  obtain ⟨c, hc, rfl⟩ := h
  simpa [numberPoint, Pi.smul_apply, smul_eq_mul] using hc

theorem readout_of_equivalent {a : ℂ} {p : H} (h : Equivalent (numberPoint a) p) :
    p 1 / p 0 = a := by
  obtain ⟨c, hc, rfl⟩ := h
  simp [numberPoint, Pi.smul_apply, smul_eq_mul, hc]

/-- Every intermediate is valid for arbitrary finite representatives, not only
for representatives normalized to first coordinate one. -/
theorem valid_representatives (p q : Number) {k : Kind} (e : Construction k)
    (h : Valid (coordinates (readout p) (readout q)) e) :
    Valid (frame p.val q.val) e :=
  (valid_equivalent (frame_equivalent (number_equivalent p) (number_equivalent q)) e).mp h

theorem model_representatives (p q : Number) (e : Construction .point) {a : ℂ}
    (h : eval (coordinates (readout p) (readout q)) e = numberPoint a) :
    Equivalent (numberPoint a) (eval (frame p.val q.val) e) := by
  rw [← h]
  exact eval_equivalent (frame_equivalent (number_equivalent p) (number_equivalent q)) e

theorem add_finite (p q : Number) :
    eval (frame p.val q.val) addConstruction 0 ≠ 0 ∧
      eval (frame p.val q.val) addConstruction 2 = 0 :=
  finite_of_equivalent (model_representatives p q _ (add_coordinates _ _))

theorem neg_finite (p : Number) :
    eval (frame p.val p.val) negConstruction 0 ≠ 0 ∧
      eval (frame p.val p.val) negConstruction 2 = 0 :=
  finite_of_equivalent (model_representatives p p _ (neg_coordinates _ _))

theorem sub_finite (p q : Number) :
    eval (frame p.val q.val) subConstruction 0 ≠ 0 ∧
      eval (frame p.val q.val) subConstruction 2 = 0 :=
  finite_of_equivalent (model_representatives p q _ (sub_coordinates _ _))

theorem mul_finite (p q : Number) :
    eval (frame p.val q.val) mulConstruction 0 ≠ 0 ∧
      eval (frame p.val q.val) mulConstruction 2 = 0 :=
  finite_of_equivalent (model_representatives p q _ (mul_coordinates _ _))

/-- Addition is the checked incidence construction, with no coordinate arithmetic
in its data field. -/
def add (p q : Number) : Number :=
  ⟨eval (frame p.val q.val) addConstruction, add_finite p q⟩

def neg (p : Number) : Number :=
  ⟨eval (frame p.val p.val) negConstruction, neg_finite p⟩

def sub (p q : Number) : Number :=
  ⟨eval (frame p.val q.val) subConstruction, sub_finite p q⟩

def mul (p q : Number) : Number :=
  ⟨eval (frame p.val q.val) mulConstruction, mul_finite p q⟩

theorem arithmetic_valid (p q : Number) :
    Valid (frame p.val q.val) addConstruction ∧
    Valid (frame p.val p.val) negConstruction ∧
    Valid (frame p.val q.val) subConstruction ∧
    Valid (frame p.val q.val) mulConstruction :=
  ⟨valid_representatives p q _ (IncidenceValidity.addition_of_accepted _ _
      IncidenceCertificateCore.additionCertificate IncidenceCertificateCore.addition_accepted),
    valid_representatives p p _ (IncidenceValidity.negation_of_accepted _ _
      IncidenceNegSubCore.negationCertificate IncidenceNegSubCore.negation_accepted),
    valid_representatives p q _ (IncidenceValidity.subtraction_of_accepted _ _
      IncidenceNegSubCore.subtractionCertificate IncidenceNegSubCore.subtraction_accepted),
    valid_representatives p q _ (IncidenceValidity.multiplication_of_accepted _ _
      IncidenceCertificateCore.multiplicationCertificate IncidenceCertificateCore.multiplication_accepted)⟩

theorem add_readout (p q : Number) : readout (add p q) = readout p + readout q :=
  readout_of_equivalent (model_representatives p q _ (add_coordinates _ _))

theorem neg_readout (p : Number) : readout (neg p) = -readout p :=
  readout_of_equivalent (model_representatives p p _ (neg_coordinates _ _))

theorem sub_readout (p q : Number) : readout (sub p q) = readout p - readout q :=
  readout_of_equivalent (model_representatives p q _ (sub_coordinates _ _))

theorem mul_readout (p q : Number) : readout (mul p q) = readout p * readout q :=
  readout_of_equivalent (model_representatives p q _ (mul_coordinates _ _))

theorem equivalent_symm {p q : H} (h : Equivalent p q) : Equivalent q p := by
  obtain ⟨c, hc, rfl⟩ := h
  exact ⟨c⁻¹, inv_ne_zero hc, by simp [smul_smul, hc]⟩

theorem equivalent_trans {p q r : H} (hpq : Equivalent p q) (hqr : Equivalent q r) :
    Equivalent p r := by
  obtain ⟨a, ha, rfl⟩ := hpq
  obtain ⟨b, hb, rfl⟩ := hqr
  exact ⟨b * a, mul_ne_zero hb ha, by rw [smul_smul]⟩

/-- Equality of geometric numbers is projective equivalence, not equality of
arbitrarily scaled representatives. -/
theorem equivalent_iff_readout (p q : Number) :
    Equivalent p.val q.val ↔ readout p = readout q := by
  constructor
  · intro h
    exact (readout_of_equivalent (equivalent_trans (number_equivalent p) h)).symm
  · intro h
    exact equivalent_trans (equivalent_symm (number_equivalent p))
      (h ▸ number_equivalent q)

theorem add_commutative (p q : Number) : Equivalent (add p q).val (add q p).val := by
  apply (equivalent_iff_readout _ _).mpr
  simp only [add_readout]
  exact add_comm _ _

theorem add_associative (p q r : Number) :
    Equivalent (add (add p q) r).val (add p (add q r)).val := by
  apply (equivalent_iff_readout _ _).mpr
  simp only [add_readout]
  exact add_assoc _ _ _

theorem mul_associative (p q r : Number) :
    Equivalent (mul (mul p q) r).val (mul p (mul q r)).val := by
  apply (equivalent_iff_readout _ _).mpr
  simp only [mul_readout]
  exact mul_assoc _ _ _

theorem mul_distributive (p q r : Number) :
    Equivalent (mul p (add q r)).val (add (mul p q) (mul p r)).val := by
  apply (equivalent_iff_readout _ _).mpr
  simp only [add_readout, mul_readout]
  exact mul_add _ _ _

theorem mul_commutative (p q : Number) : Equivalent (mul p q).val (mul q p).val := by
  apply (equivalent_iff_readout _ _).mpr
  simp only [mul_readout]
  exact mul_comm _ _

theorem neg_involutive (p : Number) : Equivalent (neg (neg p)).val p.val := by
  apply (equivalent_iff_readout _ _).mpr
  simp only [neg_readout, neg_neg]

theorem sub_eq_add_neg (p q : Number) :
    Equivalent (sub p q).val (add p (neg q)).val := by
  apply (equivalent_iff_readout _ _).mpr
  simp only [sub_readout, add_readout, neg_readout, _root_.sub_eq_add_neg]

/-- The multiplicative unit is itself the constructed calibrated point I. -/
def unit : Number :=
  ⟨eval (coordinates 0 0) I, by rw [(frame_units 0 0).1]; simp⟩

theorem unit_readout : readout unit = 1 := by
  simp [readout, unit, (frame_units 0 0).1]

/-- Powers iterate the constructed multiplication. The index uses existing Nat. -/
def power (p : Number) : Nat → Number
  | 0 => unit
  | n + 1 => mul (power p n) p

theorem power_readout (p : Number) (n : Nat) : readout (power p n) = readout p ^ n := by
  induction n with
  | zero => simp only [power, unit_readout, pow_zero]
  | succ n ih => simp only [power, mul_readout, ih, pow_succ]

/-- The actual noncompact form gives the number line its disk/ideal/exterior
distinction. No assumption says every finite number is inside CH². -/
theorem numberPoint_self (a : ℂ) :
    HermitianCycles.signedHermitian false (numberPoint a) (numberPoint a) =
      ((1 - Complex.normSq a : ℝ) : ℂ) := by
  simp [HermitianCycles.signedHermitian, numberPoint,
    Complex.normSq_eq_conj_mul_self, mul_comm, _root_.sub_eq_add_neg]

def Interior (p : H) : Prop := 0 < (HermitianCycles.signedHermitian false p p).re
/-- Raw isotropy, which also holds for the zero vector. -/
def Isotropic (p : H) : Prop := HermitianCycles.signedHermitian false p p = 0
/-- A genuine ideal projective representative must also be nonzero. -/
def Ideal (p : H) : Prop := p ≠ 0 ∧ Isotropic p
def Exterior (p : H) : Prop := (HermitianCycles.signedHermitian false p p).re < 0

theorem ideal_ne_zero {p : H} (h : Ideal p) : p ≠ 0 := h.1

theorem zero_not_ideal : ¬ Ideal 0 := by simp [Ideal]

theorem interior_equivalent {p q : H} (h : Equivalent p q) : Interior p ↔ Interior q := by
  obtain ⟨c, hc, rfl⟩ := h
  unfold Interior
  rw [HermitianCycles.signedHermitian_smul]
  have hcstar : c * star c = (Complex.normSq c : ℂ) := Complex.mul_conj c
  rw [hcstar]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact (mul_pos_iff_of_pos_left (Complex.normSq_pos.mpr hc)).symm

theorem isotropic_equivalent {p q : H} (h : Equivalent p q) : Isotropic p ↔ Isotropic q := by
  obtain ⟨c, hc, rfl⟩ := h
  simp [Isotropic, HermitianCycles.signedHermitian_smul, hc]

theorem ideal_equivalent {p q : H} (h : Equivalent p q) : Ideal p ↔ Ideal q :=
  and_congr (equivalent_nonzero h) (isotropic_equivalent h)

theorem exterior_equivalent {p q : H} (h : Equivalent p q) : Exterior p ↔ Exterior q := by
  obtain ⟨c, hc, rfl⟩ := h
  unfold Exterior
  rw [HermitianCycles.signedHermitian_smul]
  have hcstar : c * star c = (Complex.normSq c : ℂ) := Complex.mul_conj c
  rw [hcstar]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hcpos := Complex.normSq_pos.mpr hc
  constructor
  · exact mul_neg_of_pos_of_neg hcpos
  · intro h
    by_contra hn
    have hnonneg := mul_nonneg (le_of_lt hcpos) (le_of_not_gt hn)
    exact (not_lt_of_ge hnonneg) h

theorem numberPoint_interior (a : ℂ) : Interior (numberPoint a) ↔ Complex.normSq a < 1 := by
  rw [Interior, numberPoint_self]
  simp

theorem numberPoint_ideal (a : ℂ) : Ideal (numberPoint a) ↔ Complex.normSq a = 1 := by
  rw [Ideal, Isotropic, numberPoint_self, Complex.ofReal_eq_zero, sub_eq_zero]
  constructor
  · exact fun h => h.2.symm
  · exact fun h => ⟨numberPoint_ne_zero a, h.symm⟩

theorem numberPoint_exterior (a : ℂ) : Exterior (numberPoint a) ↔ 1 < Complex.normSq a := by
  rw [Exterior, numberPoint_self]
  simp

theorem number_interior (p : Number) : Interior p.val ↔ Complex.normSq (readout p) < 1 :=
  (interior_equivalent (number_equivalent p)).symm.trans (numberPoint_interior _)

theorem number_ideal (p : Number) : Ideal p.val ↔ Complex.normSq (readout p) = 1 :=
  (ideal_equivalent (number_equivalent p)).symm.trans (numberPoint_ideal _)

theorem number_exterior (p : Number) : Exterior p.val ↔ 1 < Complex.normSq (readout p) :=
  (exterior_equivalent (number_equivalent p)).symm.trans (numberPoint_exterior _)

/-- The chosen frame includes two ideal unit points and three exterior points. -/
theorem frame_domains (a b : ℂ) :
    Interior (eval (coordinates a b) O) ∧
    Ideal (eval (coordinates a b) I) ∧ Ideal (eval (coordinates a b) U) ∧
    Exterior (eval (coordinates a b) X) ∧ Exterior (eval (coordinates a b) Y) ∧
    Exterior (eval (coordinates a b) S) := by
  rw [(frame_units a b).1, (frame_units a b).2]
  norm_num [Interior, Ideal, Isotropic, Exterior, O, X, Y, S, eval, coordinates, frame,
    HermitianCycles.signedHermitian, Matrix.cons_val_two, Matrix.cons_eq_zero_iff]

/-- Even the raised auxiliary point is ideal only at zero, otherwise exterior. -/
theorem raise_self (a b : ℂ) :
    HermitianCycles.signedHermitian false (eval (coordinates a b) (raise A))
      (eval (coordinates a b) (raise A)) = ((-Complex.normSq a : ℝ) : ℂ) := by
  rw [raise_coordinates]
  simp [HermitianCycles.signedHermitian, Complex.normSq_eq_conj_mul_self,
    mul_comm]

/-- An arithmetic output is interior precisely under the resulting coordinate
bound; two interior inputs alone do not supply this bound for addition. -/
theorem add_output_interior (a b : ℂ) :
    Interior (eval (coordinates a b) addConstruction) ↔ Complex.normSq (a + b) < 1 := by
  rw [add_coordinates]
  exact numberPoint_interior _

theorem mul_output_interior (a b : ℂ) :
    Interior (eval (coordinates a b) mulConstruction) ↔ Complex.normSq (a * b) < 1 := by
  rw [mul_coordinates]
  exact numberPoint_interior _

theorem add_interior (p q : Number) :
    Interior (add p q).val ↔ Complex.normSq (readout p + readout q) < 1 := by
  rw [number_interior, add_readout]

theorem neg_interior (p : Number) : Interior (neg p).val ↔ Interior p.val := by
  rw [number_interior, number_interior, neg_readout, Complex.normSq_neg]

theorem sub_interior (p q : Number) :
    Interior (sub p q).val ↔ Complex.normSq (readout p - readout q) < 1 := by
  rw [number_interior, sub_readout]

theorem mul_interior (p q : Number) :
    Interior (mul p q).val ↔ Complex.normSq (readout p * readout q) < 1 := by
  rw [number_interior, mul_readout]

end Concise.ProjectiveArithmetic
