import PrimePeriodCollision
import PrimePeriodBudget
import PrimeDigitProducts
import Mathlib.Algebra.CharP.Frobenius

/-!
# Counting shifted products on a Gaussian period orbit

After reduction modulo p, powering by p acts by translation t and the
tested n-th powers act by translation 1. Thus q = n/p acts by 1 - t.
A collision between short mixed powers bounds the number of different
digit products. This argument also applies to general pseudofields.
-/

namespace CompactDualSpectrum

private theorem period_iterate {K : Type*} [Field K] {d b : ℕ}
    {g : ZMod d → K} {s : ZMod d} (hs : ∀ x, g x ^ b = g (x + s)) (x : ZMod d) (i : ℕ) :
    g x ^ (b ^ i) = g (x + i * s) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, pow_mul, ih, hs, Nat.cast_succ, add_mul, one_mul, add_assoc]

private theorem shift_transport {K : Type*} [Field K] {n p q d : ℕ} [CharP K p]
    (hp : p.Prime) (hnq : n = p * q) (f : ZMod d → K) (t : ZMod d)
    (hf : ∀ x, (f x) ^ p = f (x + t)) (a : ℕ)
    (hs : ∀ x, (f x + a) ^ n = f (x + 1) + a) (i j : ℕ) :
    (f 0 + a) ^ (q ^ i * p ^ j) = f (i * (1 - t) + j * t) + a := by
  haveI : Fact p.Prime := ⟨hp⟩
  let g := fun x => f x + (a : K)
  have hpg (x) : g x ^ p = g (x + t) := by
    change frobenius K p (f x + a) = f (x + t) + a
    rw [map_add, map_natCast, frobenius_def, hf]
  have hqg (x) : g x ^ q = g (x + (1 - t)) := by
    apply (frobenius K p).injective
    rw [frobenius_def, frobenius_def, ← pow_mul, mul_comm q, ← hnq, hpg,
      show x + (1 - t) + t = x + 1 by abel]
    exact hs x
  change g 0 ^ (q ^ i * p ^ j) = g _
  rw [pow_mul, period_iterate hqg, zero_add, period_iterate hpg]

/-- The counting argument only needs distinct prime-field shifts. They
can be represented by an arbitrary sequence of natural numbers. -/
theorem period_orbit_contradiction_of_reps {K : Type*} [Field K] {n p q d : ℕ} [NeZero d]
    [CharP K p] (hn : 1 < n) (h32 : 32 ≤ aksBits n) (hd : (aksBits n - 1) ^ 2 < 3 * d)
    (hp : p.Prime) (hnq : n = p * q) (hpow : ¬ ∃ k : ℕ, n = p ^ k)
    (rep : ℕ → ℕ)
    (hrep : Set.InjOn (fun i => (rep i : K)) (Set.Iio (periodChecks (aksBits n) d)))
    (f : ZMod d → K) (hinj : Function.Injective f)
    (t : ZMod d) (hf : ∀ x, (f x) ^ p = f (x + t))
    (hs : ∀ a : ℕ, a < periodChecks (aksBits n) d → ∀ x,
      (f x + rep a) ^ n = f (x + 1) + rep a) : False := by
  classical
  let k := periodChecks (aksBits n) d
  have hL : n < 2 ^ aksBits n := Nat.lt_log2_self
  obtain ⟨hdeg, hbig⟩ := period_budget hn hL h32 hd
  have hq : 0 < q := Nat.pos_of_ne_zero (fun h => by simp [h] at hnq; omega)
  let A := (Finset.range k).image (fun a : ℕ => (rep a : K))
  have hA : A.card = k := by
    rw [show A = _ from rfl, Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj he
    exact hrep (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) he
  let S := Finset.univ.image f
  have hS : S.card = d := by
    unfold S
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, ZMod.card]
  have hpoints : ∀ w ∈ S, ∃ m : ℕ, ∀ a ∈ A, (f 0 + a) ^ m = w + a := by
    intro w hw
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
    refine ⟨n ^ i.val, ?_⟩
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    have h := period_iterate (g := fun x => f x + (rep b : K)) (s := 1)
      (hs b (Finset.mem_range.mp hb)) 0 i.val
    simpa only [ZMod.natCast_zmod_val, mul_one, zero_add] using h
  obtain ⟨u, v, huv, hv, i, j, i', j', hu', hv', he⟩ := period_collision hp hnq hq hpow
    (fun i j => (i : ZMod d) * (1 - t) + (j : ZMod d) * t)
  have hcol : ∀ a ∈ A, (f 0 + a) ^ u = (f 0 + a) ^ v := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    have h := shift_transport hp hnq f t hf (rep b) (hs b (Finset.mem_range.mp hb))
    rw [hu', hv', h, h, he]
  have h := digit_products_bound (show 3 * A.card < 2 * S.card by
    rw [hA, hS]; exact hdeg) huv hcol hpoints
  rw [hA] at h
  exact hbig.not_ge ((Nat.pow_le_pow_left h 2).trans (by
    rw [mul_pow]; exact Nat.mul_le_mul_left 4 hv))

/-- There is no composite, non-prime-power input with a period orbit
satisfying all the shortened shift tests. The shift at zero is included. -/
theorem period_orbit_contradiction {K : Type*} [Field K] {n p q d : ℕ} [NeZero d]
    [CharP K p] (hn : 1 < n) (h32 : 32 ≤ aksBits n) (hd : (aksBits n - 1) ^ 2 < 3 * d)
    (hp : p.Prime) (hnq : n = p * q) (hpow : ¬ ∃ k : ℕ, n = p ^ k)
    (hsmall : d < p) (f : ZMod d → K) (hinj : Function.Injective f)
    (t : ZMod d) (hf : ∀ x, (f x) ^ p = f (x + t))
    (hs : ∀ a : ℕ, a < periodChecks (aksBits n) d → ∀ x,
      (f x + a) ^ n = f (x + 1) + a) : False := by
  refine period_orbit_contradiction_of_reps hn h32 hd hp hnq hpow id ?_ f hinj t hf hs
  have hL : n < 2 ^ aksBits n := Nat.lt_log2_self
  have hdeg := (period_budget hn hL h32 hd).1
  have hk : periodChecks (aksBits n) d < p := by omega
  intro i hi j hj he
  change (i : K) = j at he
  rwa [CharP.cast_eq_iff_mod_eq K p, Nat.mod_eq_of_lt ((Set.mem_Iio.mp hi).trans hk),
    Nat.mod_eq_of_lt ((Set.mem_Iio.mp hj).trans hk)] at he

end CompactDualSpectrum

#print axioms CompactDualSpectrum.period_orbit_contradiction_of_reps
#print axioms CompactDualSpectrum.period_orbit_contradiction
