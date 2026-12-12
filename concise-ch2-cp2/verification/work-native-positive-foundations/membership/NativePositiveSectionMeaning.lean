import NativePositiveMeaning
import NativeJointSectionInterpretation

/-! The new positive rules hold on the original datum's actual scalar sections.
Every law is proved through the existing faithful complex readout. This is the
legacy comparison route: it retains Mathlib and the full complex carrier, and
does not replace the separate Mathlib-free Gaussian construction. -/
noncomputable section
set_option maxHeartbeats 0
namespace Concise.NativePositiveSectionMeaning
open NativeJointTypedMeaning NativeJointScalarReflectionSemantics
open NativePositiveMeaning
universe u
variable {Scalar : Type u} {ops : ScalarOps Scalar}

theorem numeral_readout (I : ComplexInterpretation ops) (n : Nat) :
    I.readout (numeralValue ops n) = (n : ℂ) := by
  induction n with
  | zero => simpa only [numeralValue, Nat.cast_zero] using I.map_zero
  | succ n ih =>
    cases n with
    | zero => simpa only [Nat.zero_add, numeralValue, Nat.cast_one] using I.map_one
    | succ n =>
      change I.readout (ops.add (numeralValue ops (n + 1)) ops.one) = ((n + 1 + 1 : Nat) : ℂ)
      simp only [I.map_add, ih, I.map_one, Nat.cast_add, Nat.cast_one]

def laws (I : ComplexInterpretation ops) : Laws ops where
  normSumZero := by
    intro a b h
    have hc := congrArg I.readout h
    simp only [I.map_add, I.map_mul, I.map_star, I.map_zero] at hc
    have hn : ((Complex.normSq (I.readout a) + Complex.normSq (I.readout b) : ℝ) : ℂ) = 0 := by
      simpa only [Complex.ofReal_add, Complex.normSq_eq_conj_mul_self, ← Complex.star_def] using hc
    have hr : Complex.normSq (I.readout a) + Complex.normSq (I.readout b) = 0 := by
      simpa only [Complex.ofReal_re, Complex.zero_re] using congrArg Complex.re hn
    have ha : Complex.normSq (I.readout a) = 0 :=
      le_antisymm (by linarith [Complex.normSq_nonneg (I.readout b)]) (Complex.normSq_nonneg _)
    have hb : Complex.normSq (I.readout b) = 0 :=
      le_antisymm (by linarith [Complex.normSq_nonneg (I.readout a)]) (Complex.normSq_nonneg _)
    constructor
    · apply I.injective
      rw [I.map_zero]
      exact Complex.normSq_eq_zero.mp ha
    · apply I.injective
      rw [I.map_zero]
      exact Complex.normSq_eq_zero.mp hb
  positiveNumeral := by
    intro n hn h
    have hc := congrArg I.readout h
    rw [numeral_readout, I.map_zero] at hc
    exact hn (by exact_mod_cast hc)

def sectionLaws (compact : Bool) : Laws (NativeJointSectionInterpretation.ops compact) :=
  laws (NativeJointSectionInterpretation.interpretation compact)

theorem rules_sound (compact : Bool) (Index : Type) :
    NativeJointExtensible.RuleSound (Index := Index)
      (NativeJointSectionInterpretation.ops compact) NativePositiveCore.extendedInfer :=
  extended_sound _ (sectionLaws compact) (NativeJointSectionInterpretation.rules_sound compact Index)

end Concise.NativePositiveSectionMeaning
