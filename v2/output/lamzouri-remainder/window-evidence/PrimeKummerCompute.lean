import PrimeKummerPack
import PrimeKummerEuler
import Mathlib.RingTheory.AdjoinRoot

/-!
# One shifted power modulo X^d - 3

Evaluate the reduced vectors in any target ring containing a root of
`X^d - 3`. For the prime direction the target is the quotient ring itself,
where the first d powers of the root form a basis even for a reducible
or inseparable modulus.
-/

namespace CompactDualSpectrum

namespace KummerCompute

variable {n d : ℕ} [NeZero n]

private abbrev Coeffs (n d : ℕ) := Vector (ZMod n) d

/-- The two contributions are added even if they occupy the same slot. -/
private def shifted (n d e : ℕ) [NeZero n] : Coeffs n d :=
  let c : ZMod n := kummerPow n 3 (e / d)
  Vector.ofFn fun i ↦ (if e % d = i.val then c else 0) + (if 0 = i.val then 1 else 0)

/-- Multiplication by X+1 adds the previous coefficient, wrapping
the leading coefficient with a factor of 3. -/
private def shiftAdd (u : Coeffs n d) : Coeffs n d :=
  Vector.ofFn fun i ↦ u[i.val] +
    (if i.val = 0 then 3 * u[d - 1]'(by have := i.isLt; omega) else u[i.val - 1]'(by omega))

private def power (n d e : ℕ) [NeZero n] : Coeffs n d × ℕ :=
  if e = 0 then (Vector.ofFn (fun i ↦ if 0 = i.val then 1 else 0), 0)
  else if e = 1 then (shifted n d 1, 0)
  else
    let half := power n d (e / 2)
    let square := kummerMul half.1 half.1
    (if e % 2 = 0 then square else shiftAdd square, half.2 + 1)
termination_by e
decreasing_by omega

variable {K : Type*} [CommRing K] (φ : ZMod n →+* K) {x : K}

private def eval (x : K) (u : Coeffs n d) : K :=
  ∑ i : Fin d, φ u[i.val] * x ^ i.val

omit [NeZero n] in
private theorem eval_single {e : ℕ} (he : e < d) (c : ZMod n) (x : K) :
    (∑ i : Fin d, φ (if e = i.val then c else 0) * x ^ i.val) = φ c * x ^ e := by
  rw [Fintype.sum_eq_single (⟨e, he⟩ : Fin d)]
  · simp
  · intro i hi
    have hne : e ≠ i.val := fun h ↦ hi (Fin.ext h.symm)
    rw [if_neg hne, map_zero, zero_mul]

private theorem reduce_pow (hx : x ^ d = 3) (e : ℕ) :
    (3 : K) ^ (e / d) * x ^ (e % d) = x ^ e := by
  rw [← hx, ← pow_mul, ← pow_add, Nat.div_add_mod]

private theorem eval_shifted (hd : 0 < d) (hx : x ^ d = 3) (e : ℕ) :
    eval φ x (shifted n d e) = x ^ e + 1 := by
  simp only [eval, shifted, Vector.getElem_ofFn, map_add, add_mul, Finset.sum_add_distrib]
  rw [eval_single φ (Nat.mod_lt _ hd), eval_single φ hd, kummerPow_spec, Nat.cast_ofNat,
    map_pow, map_ofNat, reduce_pow hx, map_one, pow_zero, one_mul]

omit [NeZero n] in
private theorem eval_shiftAdd (hd : 0 < d) (hx : x ^ d = 3) (u : Coeffs n d) :
    eval φ x (shiftAdd u) = eval φ x u * (x + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [mul_add, mul_one, add_comm (_ * x)]
  simp only [eval, shiftAdd, Vector.getElem_ofFn, map_add, add_mul, Finset.sum_add_distrib]
  congr 1
  rw [Fin.sum_univ_succ, Finset.sum_mul, Fin.sum_univ_castSucc (f := fun i : Fin (m+1) ↦
    φ u[i.val] * x ^ i.val * x), add_comm]
  simp only [Fin.val_zero, Fin.val_succ, Fin.val_last, Fin.val_castSucc, Nat.succ_sub_one,
    Nat.succ_ne_zero, if_false, if_true, map_mul, map_ofNat, pow_zero, mul_one, pow_succ,
    mul_assoc]
  rw [← hx, pow_succ, mul_comm (x ^ m * x)]

private theorem eval_mul (hd : 0 < d) (hx : x ^ d = 3) (u v : Coeffs n d) :
    eval φ x (kummerMul u v) = eval φ x u * eval φ x v := by
  simp only [eval, kummerMul_apply, map_sum, Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [eval_single φ (Nat.mod_lt _ hd), map_mul, map_mul, map_pow, map_ofNat,
    mul_assoc, reduce_pow hx, pow_add]
  ac_rfl

private theorem eval_power (hd : 0 < d) (hx : x ^ d = 3) (e : ℕ) :
    eval φ x (power n d e).1 = (x + 1) ^ e := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    rw [power]
    split
    · subst e
      simp only [eval, Vector.getElem_ofFn, eval_single φ hd, map_one, pow_zero, one_mul]
    split
    · subst e
      simp only [eval_shifted φ hd hx, pow_one]
    have hh := ih (e / 2) (by omega)
    have hs := eval_mul φ hd hx (power n d (e / 2)).1 (power n d (e / 2)).1
    rw [hh, ← pow_add] at hs
    dsimp only
    split
    · rw [hs, show e / 2 + e / 2 = e by omega]
    · rw [eval_shiftAdd φ hd hx, hs, ← pow_succ, show e / 2 + e / 2 + 1 = e by omega]

end KummerCompute

open KummerCompute

/-- One binary power, compared with the direct reduction of X^n + 1. -/
def kummerTest (n d : ℕ) [NeZero n] : Bool :=
  decide ((power n d n).1 = shifted n d n)

/-- Number of calls to `kummerMul` in the one-shift test. -/
def kummerConvolutions (n d : ℕ) [NeZero n] : ℕ :=
  (power n d n).2

theorem kummerConvolutions_eq_log2 (n d : ℕ) [NeZero n] :
    kummerConvolutions n d = n.log2 := by
  have aux (e : ℕ) : (power n d e).2 = e.log2 := by
    induction e using Nat.strong_induction_on with
    | h e ih =>
      rw [power]
      split
      · subst e; rfl
      split
      · subst e; rfl
      have hh := ih (e / 2) (by omega)
      rw [Nat.log2_def e, if_pos (by omega : 2 ≤ e)]
      exact congrArg Nat.succ hh
  exact aux n

theorem kummerConvolutions_le_log2 (n d : ℕ) [NeZero n] :
    kummerConvolutions n d ≤ n.log2 :=
  (kummerConvolutions_eq_log2 n d).le

/-- A passing coefficient comparison gives the identity at every root
in every residue characteristic dividing n. -/
theorem kummerTest_eval {n d p : ℕ} [NeZero n] (hd : 1 < d) (_hp : p.Prime) (hpn : p ∣ n)
    (ht : kummerTest n d = true) {K : Type*} [Field K] [CharP K p]
    {x : K} (hx : x ^ d = (3 : K)) : (x + 1) ^ n = x ^ n + 1 := by
  rw [kummerTest, decide_eq_true_eq] at ht
  have h := congrArg (eval (ZMod.castHom hpn K) x) ht
  have hd0 : 0 < d := by omega
  rwa [eval_power _ hd0 hx, eval_shifted _ hd0 hx] at h

open Polynomial in
/-- The monic quotient has unique reduced coefficients. Frobenius in
prime characteristic gives equality before the quotient map is applied. -/
theorem kummerTest_prime {n d : ℕ} [NeZero n] (hp : n.Prime) (hd : 1 < d) :
    kummerTest n d = true := by
  haveI : Fact n.Prime := ⟨hp⟩
  have hd0 : 0 < d := by omega
  let f : Polynomial (ZMod n) := X ^ d - C 3
  have hf : f.Monic := monic_X_pow_sub_C _ hd0.ne'
  have hdeg : f.natDegree = d := natDegree_X_pow_sub_C
  have hx : AdjoinRoot.root f ^ d = 3 := by
    have h : AdjoinRoot.mk f (X ^ d - C 3) = 0 := AdjoinRoot.mk_self
    rwa [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, map_ofNat, sub_eq_zero] at h
  have hli : LinearIndependent (ZMod n) (fun i : Fin d ↦ AdjoinRoot.root f ^ i.val) := by
    rw [← hdeg]
    let B := AdjoinRoot.powerBasis' hf
    have he : (fun i : Fin B.dim ↦ B.gen ^ i.val) = B.basis := funext fun i ↦
      (B.basis_eq_pow i).symm
    exact he.symm ▸ B.basis.linearIndependent
  have hinj : Function.Injective (eval (algebraMap (ZMod n) (AdjoinRoot f))
      (AdjoinRoot.root f) (d := d)) := by
    intro u v h
    apply Vector.ext
    intro i hi
    refine Fintype.linearIndependent_iffₛ.mp hli (fun j ↦ u[j.val]) (fun j ↦ v[j.val])
      ?_ ⟨i, hi⟩
    simpa only [Algebra.smul_def] using h
  rw [kummerTest, decide_eq_true_eq]
  apply hinj
  rw [eval_power _ hd0 hx, eval_shifted _ hd0 hx]
  have h : (X + 1 : Polynomial (ZMod n)) ^ n = X ^ n + 1 := by
    rw [add_pow_char, one_pow]
  simpa only [map_pow, map_add, map_one, AdjoinRoot.mk_X] using congrArg (AdjoinRoot.mk f) h

end CompactDualSpectrum

#print axioms CompactDualSpectrum.kummerConvolutions_eq_log2
#print axioms CompactDualSpectrum.kummerConvolutions_le_log2
#print axioms CompactDualSpectrum.kummerTest_eval
#print axioms CompactDualSpectrum.kummerTest_prime
