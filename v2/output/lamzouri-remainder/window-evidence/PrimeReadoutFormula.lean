import PrimeReadoutInteger
import PrimeReadoutDepth
import PrimeReadoutPhase

/-!
# Limits of a single arithmetic formula on the seventy Fourier coordinates

An expression is a tree with constants and input leaves, using binary
addition, subtraction, multiplication and division. Every division must
have a nonzero denominator on the required inputs. The unshared tree size
can be much larger than the size of a program reusing subexpressions.
-/

noncomputable section
namespace CompactDualSpectrum.Readout

open CompactDualSpectrum.GridComparison

local instance : Fact pR.Prime := ⟨p256_field_prime⟩
local instance : NeZero nR := ⟨by decide +kernel⟩

/-- A single fraction valid on all nonzero labels may be undefined at
zero. If its degrees are small and the denominator is nonzero at zero,
the same fraction necessarily takes the value n/2 there. -/
theorem nonzero_extension (A B : Form)
    (hr : ∀ k, k ≠ 0 → MvPolynomial.eval (tuple k) A = u k * MvPolynomial.eval (tuple k) B)
    (hd : 138 * max A.totalDegree B.totalDegree < nR - 1) :
    MvPolynomial.eval (tuple 0) B = 0 ∨
      2 * MvPolynomial.eval (tuple 0) A = (nR : ℂ) * MvPolynomial.eval (tuple 0) B := by
  obtain ⟨P,hp,ep⟩ := pullback A
  obtain ⟨Q,hq,eq⟩ := pullback B
  have ht : Function.Injective (fun k => (parameter k : ℂ)) :=
    Rat.cast_injective.comp parameter_injective
  have h0 : (parameter 0 : ℂ) = 0 := by
    simp [parameter, Direct.signed, Direct.raw]
  have hn (k : ZMod nR) : (parameter (-k) : ℂ) = -(parameter k : ℂ) := by
    simp only [parameter, map_neg, Direct.signed_neg, Rat.cast_neg]
  have he (k : ZMod nR) : Q.eval (parameter k : ℂ) = MvPolynomial.eval (tuple k) B :=
    eq (forward k)
  have hf (k : ZMod nR) : P.eval (parameter k : ℂ) = MvPolynomial.eval (tuple k) A :=
    ep (forward k)
  rw [← he 0, ← hf 0, h0]
  apply parity_extension _ ht h0 hn u nR opposite_sum P Q
  · intro k hk
    rw [hf,he,hr k hk]
  · rw [Nat.card_eq_fintype_card,ZMod.card]
    omega

/-- Nonconstant odd-order phases on any subset of inputs. No condition
is imposed at zero unless it is itself in the subset. -/
theorem phase_on_subset {I : Type*} [Finite I] (idx : I → ZMod nR)
    (hi : Function.Injective idx) {m : ℕ} (hm : Odd m)
    {ζ : ℂ} (hz : IsPrimitiveRoot ζ m) (w : I → ℂ)
    (hw : ∀ i, w i ^ m = 1) (hvar : ∃ i j, w i ≠ w j) (A B : Form)
    (hb : ∀ i, MvPolynomial.eval (tuple (idx i)) B ≠ 0)
    (hr : ∀ i, MvPolynomial.eval (tuple (idx i)) A =
       w i * MvPolynomial.eval (tuple (idx i)) B) :
    Nat.card I ≤ 207 * max A.totalDegree B.totalDegree := by
  obtain ⟨P,hp,ep⟩ := pullback A
  obtain ⟨Q,hq,eq⟩ := pullback B
  have he (i : I) : Q.eval ((parameter ∘ idx) i : ℂ) =
      MvPolynomial.eval (tuple (idx i)) B := eq (forward (idx i))
  have hf (i : I) : P.eval ((parameter ∘ idx) i : ℂ) =
      MvPolynomial.eval (tuple (idx i)) A := ep (forward (idx i))
  have low := phase_bound hm hz (parameter ∘ idx) (parameter_injective.comp hi)
    w hw hvar P Q (fun i => by rw [he]; exact hb i)
      (fun i => by rw [hf, he, hr])
  omega

/-- Regular single-formula evaluation bounds, as opposed to general
algorithms or circuits with a bound on the number of distinct gates. -/
theorem integer_formula (e : Expr 70)
    (hreg : ∀ k, e.Regular (tuple k)) (h : ∀ k, e.eval (tuple k) = u k) :
    nR - 1 ≤ 138 * e.leaves ∧ 249 ≤ e.depth := by
  obtain ⟨A,B,hA,hB,he⟩ := e.fraction_size
  have low : nR - 1 ≤ 138 * e.leaves := by
    refine (integer_degree_uniform A B (fun k => (he _ (hreg k)).1) ?_).trans
      (Nat.mul_le_mul_left _ (max_le hA hB))
    intro k
    obtain ⟨hn,hv⟩ := he _ (hreg k)
    exact (div_eq_iff hn).mp (hv.symm.trans (h k))
  refine ⟨low,?_⟩
  by_contra! hd
  have hpow := e.leaves_le_pow_depth.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show e.depth ≤ 248 by omega))
  exact (show ¬ nR - 1 ≤ 138 * 2^248 by decide +kernel)
    (low.trans (Nat.mul_le_mul_left _ hpow))

/-- Even if zero is excluded, the bound for an odd-order phase still
applies to the other n−1 inputs. -/
theorem phase_formula {ζ : ℂ} (hz : IsPrimitiveRoot ζ nR)
    (e : Expr 70) (hreg : ∀ k, k ≠ 0 → e.Regular (tuple k))
    (h : ∀ k : ZMod nR, k ≠ 0 → e.eval (tuple k) = ζ^k.val) :
    nR - 1 ≤ 207 * e.leaves ∧ 249 ≤ e.depth := by
  let I := {k : ZMod nR // k ≠ 0}
  let w (i : I) := ζ^i.val.val
  have hcard : Nat.card I = nR - 1 := by
    rw [Nat.card_eq_fintype_card]
    simpa only [Fintype.card_subtype_eq,ZMod.card] using
      Fintype.card_subtype_compl (fun k : ZMod nR => k = 0)
  have hw (i : I) : w i ^ nR = 1 := by
    rw [show w i = ζ^i.val.val from rfl, ← pow_mul, Nat.mul_comm,
      pow_mul, hz.pow_eq_one, one_pow]
  have hvar : ∃ i j : I, w i ≠ w j := by
    refine ⟨⟨1,by decide +kernel⟩,⟨2,by decide +kernel⟩,?_⟩
    intro he
    have he' := hz.pow_inj (ZMod.val_lt (1 : ZMod nR)) (ZMod.val_lt (2 : ZMod nR)) he
    exact (by decide +kernel : (1 : ZMod nR) ≠ 2) (ZMod.val_injective nR he')
  obtain ⟨A,B,hA,hB,he⟩ := e.fraction_size
  have low : nR - 1 ≤ 207 * e.leaves := by
    rw [← hcard]
    refine (phase_on_subset (I := I) Subtype.val Subtype.val_injective
      (Nat.odd_iff.mpr (by decide +kernel)) hz w hw hvar A B
        (fun i => (he _ (hreg i.val i.property)).1) ?_).trans
      (Nat.mul_le_mul_left _ (max_le hA hB))
    intro i
    obtain ⟨hn,hv⟩ := he _ (hreg i.val i.property)
    exact (div_eq_iff hn).mp (hv.symm.trans (h _ i.property))
  refine ⟨low,?_⟩
  by_contra! hd
  have hpow := e.leaves_le_pow_depth.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show e.depth ≤ 248 by omega))
  exact (show ¬ nR - 1 ≤ 207 * 2^248 by decide +kernel)
    (low.trans (Nat.mul_le_mul_left _ hpow))

#print axioms nonzero_extension
#print axioms phase_on_subset
#print axioms integer_formula
#print axioms phase_formula

end CompactDualSpectrum.Readout

