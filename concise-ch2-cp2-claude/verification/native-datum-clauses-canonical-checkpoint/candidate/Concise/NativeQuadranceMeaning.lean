import Concise.NativeQuadranceCore
import Concise.NativeGeometrySemantics
import Concise.QuadranceSpread

/-! The native quantified sentence denotes the actual retained and discarded
signed projection norms. Interpretation uses definitions, not previous proofs
of the projection norm or quadrance-spread identity. -/
noncomputable section
namespace Concise.NativeQuadranceMeaning
open NativeGeometryCore NativeGeometrySemantics NativeQuadranceCore HermitianCycles

def evalVec (ρ : Nat → ℂ) (v : Vec) : Homogeneous :=
  ![evalTerm ρ v.1,evalTerm ρ v.2.1,evalTerm ρ v.2.2]

/-- Universal closure already ranges over every complex scalar valuation. -/
theorem holds_all_iff (i : Nat) (f : Formula) :
    Holds (.all i f) ↔ Holds f := by
  constructor
  · intro h ρ
    have hf := h ρ (ρ i)
    simpa only [Function.update_eq_self] using hf
  · intro h ρ c
    exact h (Function.update ρ i c)

theorem pairing_meaning (compact : Bool) (ρ : Nat → ℂ) (x p : Vec) :
    evalTerm ρ (pairing compact x p) = signedHermitian compact (evalVec ρ x) (evalVec ρ p) := by
  cases compact <;> simp [pairing,evalTerm,evalVec,signedHermitian]

def valuation (x p : Homogeneous) : Nat → ℂ
  | 0 => x 0
  | 1 => x 1
  | 2 => x 2
  | 3 => p 0
  | 4 => p 1
  | 5 => p 2
  | _ => 0

theorem alpha_meaning (compact : Bool) (ρ : Nat → ℂ) :
    evalTerm ρ (alpha compact) =
      signedHermitian compact (evalVec ρ x) (evalVec ρ p) /
        signedHermitian compact (evalVec ρ p) (evalVec ρ p) := by
  change evalTerm ρ (hxp compact) * (evalTerm ρ (hpp compact))⁻¹ = _
  simp only [hxp,hpp,pairing_meaning,div_eq_mul_inv]

theorem retained_meaning (compact : Bool) (ρ : Nat → ℂ) :
    evalVec ρ (retained compact) = QuadranceSpread.projected compact (evalVec ρ x) (evalVec ρ p) := by
  change ![evalTerm ρ x.1 + -(evalTerm ρ (alpha compact) * evalTerm ρ p.1),
    evalTerm ρ x.2.1 + -(evalTerm ρ (alpha compact) * evalTerm ρ p.2.1),
    evalTerm ρ x.2.2 + -(evalTerm ρ (alpha compact) * evalTerm ρ p.2.2)] = _
  rw [alpha_meaning]
  ext i
  fin_cases i <;> simp [QuadranceSpread.projected,evalVec,sub_eq_add_neg,smul_eq_mul]

theorem discarded_meaning (compact : Bool) (ρ : Nat → ℂ) :
    evalVec ρ (discarded compact) = QuadranceSpread.discarded compact (evalVec ρ x) (evalVec ρ p) := by
  change evalVec ρ (discarded compact) =
    evalVec ρ x - QuadranceSpread.projected compact (evalVec ρ x) (evalVec ρ p)
  rw [← retained_meaning]
  change ![evalTerm ρ x.1 + -(evalTerm ρ (retained compact).1),
    evalTerm ρ x.2.1 + -(evalTerm ρ (retained compact).2.1),
    evalTerm ρ x.2.2 + -(evalTerm ρ (retained compact).2.2)] = _
  ext i
  fin_cases i <;> simp [evalVec,sub_eq_add_neg]

theorem quadrance_meaning (compact : Bool) (ρ : Nat → ℂ) :
    evalTerm ρ (quadrance compact) = QuadranceSpread.quadrance compact (evalVec ρ x) (evalVec ρ p) := by
  change evalTerm ρ (pairing compact (retained compact) (retained compact)) *
    (evalTerm ρ (hxx compact))⁻¹ = _
  rw [pairing_meaning,retained_meaning]
  simp only [hxx,pairing_meaning,QuadranceSpread.quadrance,div_eq_mul_inv]

theorem spread_meaning (compact : Bool) (ρ : Nat → ℂ) :
    evalTerm ρ (spread compact) = QuadranceSpread.pointLineSpread compact (evalVec ρ x) (evalVec ρ p) := by
  change evalTerm ρ (pairing compact (discarded compact) (discarded compact)) *
    (evalTerm ρ (hxx compact))⁻¹ = _
  rw [pairing_meaning,discarded_meaning]
  simp only [hxx,pairing_meaning,QuadranceSpread.pointLineSpread,div_eq_mul_inv]

theorem domain_meaning (compact : Bool) (ρ : Nat → ℂ) :
    evalFormula ρ (domain compact) ↔ QuadranceSpread.PairDomain compact (evalVec ρ x) (evalVec ρ p) := by
  simp only [domain,evalFormula,hxx,hpp,pairing_meaning,QuadranceSpread.PairDomain]

theorem conclusion_meaning (compact : Bool) (ρ : Nat → ℂ) :
    evalFormula ρ (conclusion compact) ↔
      QuadranceSpread.quadrance compact (evalVec ρ x) (evalVec ρ p) +
        QuadranceSpread.pointLineSpread compact (evalVec ρ x) (evalVec ρ p) = 1 := by
  change (evalTerm ρ (quadrance compact) + evalTerm ρ (spread compact) = 1) ↔ _
  rw [quadrance_meaning,spread_meaning]

theorem valuation_x (a b : Homogeneous) : evalVec (valuation a b) x = a := by
  ext i; fin_cases i <;> rfl

theorem valuation_p (a b : Homogeneous) : evalVec (valuation a b) p = b := by
  ext i; fin_cases i <;> rfl

/-- Exact whole-statement interpretation, including both nonnull hypotheses and
all six complex coordinate quantifiers; no previous identity proof is used. -/
theorem sentence_iff (compact : Bool) : Holds (sentence compact) ↔
    ∀ a b : Homogeneous, QuadranceSpread.PairDomain compact a b →
      QuadranceSpread.quadrance compact a b + QuadranceSpread.pointLineSpread compact a b = 1 := by
  simp only [sentence,closeSix,holds_all_iff]
  constructor
  · intro h a b hd
    have hv := h (valuation a b)
    change evalFormula (valuation a b) (domain compact) →
      evalFormula (valuation a b) (conclusion compact) at hv
    have hdomain : evalFormula (valuation a b) (domain compact) :=
      (domain_meaning compact _).mpr (by simpa only [valuation_x,valuation_p] using hd)
    have hresult := (conclusion_meaning compact _).mp (hv hdomain)
    simpa only [valuation_x,valuation_p] using hresult
  · intro h ρ hd
    exact (conclusion_meaning compact ρ).mpr
      (h (evalVec ρ x) (evalVec ρ p) ((domain_meaning compact ρ).mp hd))

/-- Arbitrary accepted native code yields the actual geometric sentence. -/
theorem quadrance_spread_of_accepted (compact : Bool) (code : Proof)
    (h : check code (sentence compact) = true) (a b : Homogeneous)
    (hd : QuadranceSpread.PairDomain compact a b) :
    QuadranceSpread.quadrance compact a b + QuadranceSpread.pointLineSpread compact a b = 1 :=
  (sentence_iff compact).mp (NativeGeometrySemantics.check_sound code (sentence compact) h) a b hd

end Concise.NativeQuadranceMeaning
