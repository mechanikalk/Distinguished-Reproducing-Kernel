import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
Cyclic convolution over Z/nZ imposes X^r = 1. Its Fourier evaluations are
taken in characteristic p for each p dividing n. No roots need to be found
by the decision procedure. The choice of p occurs only in the soundness proof.
-/

namespace CompactDualSpectrum

open AddMonoidAlgebra

/-- A single shifted AKS identity in the finite cyclic group ring. -/
def cyclicShiftLaw (n r a : ℕ) : Prop :=
  let X := single (1 : ZMod r) (1 : ZMod n)
  (X + (a : AddMonoidAlgebra (ZMod n) (ZMod r))) ^ n = X ^ n + a

private theorem prime_nat_pow {p : ℕ} (hp : p.Prime) {R : Type*}
    [CommRing R] [CharP R p] (a : ℕ) : (a : R) ^ p = a := by
  haveI : Fact p.Prime := ⟨hp⟩
  exact map_natCast (frobenius R p) a

theorem cyclicShiftLaw_of_prime {n : ℕ} (hp : n.Prime) (r a : ℕ) :
    cyclicShiftLaw n r a := by
  haveI : Fact n.Prime := ⟨hp⟩
  haveI : CharP (AddMonoidAlgebra (ZMod n) (ZMod r)) n := by
    constructor
    intro k
    rw [AddMonoidAlgebra.natCast_def, single_eq_zero, ZMod.natCast_eq_zero_iff]
  dsimp only [cyclicShiftLaw]
  rw [add_pow_char, prime_nat_pow hp]

/-- A character on the cyclic group defined by any r-th root, including
those of smaller order. -/
noncomputable def modeCharacter {r : ℕ} [NeZero r] {K : Type*} [Field K]
    (z : K) (hz : z ^ r = 1) : Multiplicative (ZMod r) →* K where
  toFun i := z ^ i.toAdd.val
  map_one' := by simp
  map_mul' i j := by
    change z ^ (i.toAdd + j.toAdd).val = _
    rw [ZMod.val_add, ← pow_eq_pow_mod _ hz, pow_add]

/-- Reduction and Fourier evaluation together yield an identity at every
r-th root over any field of characteristic p dividing n. -/
theorem cyclicShiftLaw_eval {n r a p : ℕ} (hr : 1 < r) (hpn : p ∣ n)
    (h : cyclicShiftLaw n r a) {K : Type*} [Field K] [CharP K p]
    (z : K) (hz : z ^ r = 1) : (z + a) ^ n = z ^ n + a := by
  haveI : NeZero r := ⟨by omega⟩
  haveI : Fact (1 < r) := ⟨hr⟩
  let ev := AddMonoidAlgebra.liftNCRingHom (ZMod.castHom hpn K) (modeCharacter z hz)
    (fun _ _ ↦ Commute.all _ _)
  have hev : ev (single (1 : ZMod r) (1 : ZMod n)) = z := by
    rw [show ev = _ from rfl, liftNCRingHom_single, map_one, one_mul]
    change z ^ (1 : ZMod r).val = z
    rw [ZMod.val_one, pow_one]
  dsimp only [cyclicShiftLaw] at h
  simpa only [map_pow, map_add, map_natCast, hev] using congrArg ev h

private theorem shift_law_iterate {m r : ℕ} {K : Type*} [Field K] {c : K}
    (h : ∀ z : K, z ^ r = 1 → (z + c) ^ m = z ^ m + c) (i : ℕ)
    (z : K) (hz : z ^ r = 1) : (z + c) ^ (m ^ i) = z ^ (m ^ i) + c := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, pow_mul, ih, pow_mul]
    exact h _ (by rw [pow_right_comm, hz, one_pow])

/-- Every mixed orbit exponent n^i p^j propagates the same shifted value.
This is the recursion used by the counting argument. -/
theorem cyclicShiftLaw_orbit {n r a p : ℕ} (hr : 1 < r) (hp : p.Prime)
    (hpn : p ∣ n) (h : cyclicShiftLaw n r a) {K : Type*} [Field K] [CharP K p]
    (z : K) (hz : z ^ r = 1) (i j : ℕ) :
    (z + a) ^ (n ^ i * p ^ j) = z ^ (n ^ i * p ^ j) + a := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hf : ∀ w : K, w ^ r = 1 → (w + a) ^ p = w ^ p + a := by
    intro w _
    rw [add_pow_char, prime_nat_pow hp]
  rw [pow_mul, shift_law_iterate (cyclicShiftLaw_eval hr hpn h) i z hz, pow_mul z]
  exact shift_law_iterate hf j _ (by rw [pow_right_comm, hz, one_pow])

end CompactDualSpectrum

#print axioms CompactDualSpectrum.cyclicShiftLaw_of_prime
#print axioms CompactDualSpectrum.cyclicShiftLaw_eval
#print axioms CompactDualSpectrum.cyclicShiftLaw_orbit
