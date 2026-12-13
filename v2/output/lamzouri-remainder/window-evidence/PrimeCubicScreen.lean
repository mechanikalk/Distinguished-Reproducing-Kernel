import PrimeCubicHarmonic
import PrimeCubicCertificate

/-!
# A certified tripling screen

A proper gcd proves compositeness. A second-harmonic hit at -1 places every
prime divisor in one of two residue classes. If the frequency is large
enough, this proves primality. Any other outcome leaves the question open.
-/

namespace CompactDualSpectrum

theorem cubicMode_certifies {n x k : ℕ} (hn : 1 < n) (h3 : ¬ 3 ∣ n)
    (hsize : n.sqrt + 1 < 3 ^ (k + 1)) (hx : cubicMode n x k = -1) : n.Prime := by
  refine cubic_certificate (x := x) hn h3 hsize ?_
  intro p hp hpn
  letI : Fact p.Prime := ⟨hp⟩
  intro z hz he
  rw [← cubicMode_pair hpn hz he k, ← cubicMode_pair hpn hz he (k+1),
    cubicMode, hx, cubicTrace]
  simp only [map_neg, map_one, map_sub, map_pow, map_mul, map_ofNat]
  exact ⟨trivial, by ring⟩

/-- Preserve the sign when both critical points occur modulo different
prime factors. This uses one gcd per step, including at a mixed hit. -/
def harmonicFactor (n : ℕ) (v : ZMod n) : ℕ :=
  let w := secondTrace v
  Nat.gcd n (if w = -1 then v-1 else w+1).val

theorem harmonicFactor_dvd (n : ℕ) (v : ZMod n) : harmonicFactor n v ∣ n :=
  Nat.gcd_dvd_left _ _

theorem harmonicFactor_mixed {n : ℕ} [NeZero n] {v : ZMod n}
    (h : secondTrace v = -1) (hp : v ≠ 1) (hm : v ≠ -1) :
    1 < harmonicFactor n v ∧ harmonicFactor n v < n := by
  simpa only [harmonicFactor, if_pos h] using secondTrace_mixed_factor h hp hm

/-- The second-harmonic derivative has the additional factor v² - 3.
Keep the old factor whenever it is proper. -/
def screenDivisor (n : ℕ) (v : ZMod n) : ℕ :=
  let g := harmonicFactor n v
  if 1 < g ∧ g < n then g else Nat.gcd n (v^2-3).val

theorem screenDivisor_dvd (n : ℕ) (v : ZMod n) : screenDivisor n v ∣ n := by
  dsimp only [screenDivisor]
  split
  · exact harmonicFactor_dvd _ _
  · exact Nat.gcd_dvd_left _ _

/-- Every proper divisor found by the original derivative probe survives. -/
theorem screenDivisor_preserves {n : ℕ} [NeZero n] (x k : ℕ)
    (lo : 1 < cubicFactor n x k) (hi : cubicFactor n x k < n) :
    screenDivisor n (cubicMode n x k) = cubicFactor n x k := by
  have hne : secondTrace (cubicMode n x k) ≠ -1 := by
    rw [← cubicMode_second, ne_eq, cubicMode_second_hit_iff]
    exact hi.ne
  have he : harmonicFactor n (cubicMode n x k) = cubicFactor n x k := by
    simp only [harmonicFactor, if_neg hne]
    simp only [cubicFactor, secondTrace,
      show ∀ v : ZMod n, v^2 - 2 + 1 = v^2 - 1 by intro v; ring]
  simp only [screenDivisor, he, if_pos (And.intro lo hi)]

private def cubicScan (n bound : ℕ) : ℕ → ZMod n → ℕ → Option Bool
  | 0, _, _ => none
  | fuel+1, v, r =>
    let g := screenDivisor n v
    if 1 < g ∧ g < n then some false
    else if bound < r ∧ secondTrace v = -1 then some true
    else cubicScan n bound fuel (cubicTrace v) (r*3)

/-- One modular orbit from the supplied seed. The result none means inconclusive. -/
def cubicScreen (n x : ℕ) : Option Bool :=
  if 1 < n ∧ ¬ 3 ∣ n then cubicScan n (n.sqrt+1) (aksBits n) x 3 else none

private theorem cubicScan_sound {n : ℕ} (hn : 1 < n) (h3 : ¬ 3 ∣ n)
    (x fuel k : ℕ) {b : Bool}
    (he : cubicScan n (n.sqrt+1) fuel (cubicMode n x k) (3^(k+1)) = some b) :
    b = true ↔ n.Prime := by
  induction fuel generalizing k with
  | zero => simp [cubicScan] at he
  | succ fuel ih =>
    rw [cubicScan] at he
    split at he
    · next hg =>
      have hd := screenDivisor_dvd n (cubicMode n x k)
      obtain rfl := Option.some.inj he
      refine iff_of_false (by decide) fun hp => ?_
      rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega
    split at he
    · next hh =>
      obtain rfl := Option.some.inj he
      haveI : NeZero n := ⟨by omega⟩
      have hx := (cubicMode_second n x k).trans hh.2
      exact iff_of_true rfl (cubicMode_certifies hn h3 hh.1 hx)
    · apply ih (k+1)
      rw [cubicMode, pow_succ _ (k+1)]
      exact he

theorem cubicScreen_sound {n x : ℕ} {b : Bool} (h : cubicScreen n x = some b) :
    b = true ↔ n.Prime := by
  unfold cubicScreen at h
  split at h
  · next hh => exact cubicScan_sound hh.1 hh.2 x (aksBits n) 0 h
  · contradiction

/-- If the frequency condition is impossible, no seed can resolve a
prime input by this screen. -/
theorem cubicScreen_none {n : ℕ} (hp : n.Prime) (x : ℕ)
    (ha : ∀ a k : ℕ, n.sqrt + 1 < 3 ^ (k+1) → cubicMode n a k ≠ -1) :
    cubicScreen n x = none := by
  have h (fuel k : ℕ) :
      cubicScan n (n.sqrt+1) fuel (cubicMode n x k) (3^(k+1)) = none := by
    induction fuel generalizing k with
    | zero => rfl
    | succ fuel ih =>
      rw [cubicScan]
      split
      · next hg =>
        have hd := screenDivisor_dvd n (cubicMode n x k)
        rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega
      split
      · next he =>
        haveI : NeZero n := ⟨hp.ne_zero⟩
        exact (ha _ k he.1 ((cubicMode_second n x k).trans he.2)).elim
      · simpa only [cubicMode, pow_succ _ (k+1)] using ih (k+1)
  unfold cubicScreen
  split
  · exact h (aksBits n) 0
  · rfl

/-- No tripling step can give a positive certificate or a proper factor
if both critical polynomials are units at every step. -/
theorem cubicScreen_none_of_units {n x : ℕ} [NeZero n] (hn : 1 < n)
    (hu : ∀ k : ℕ, IsUnit ((cubicMode n x k)^2 - 1) ∧
        IsUnit ((cubicMode n x k)^2 - 3)) : cubicScreen n x = none := by
  have cop (a : ZMod n) (h : IsUnit a) : Nat.gcd n a.val = 1 := by
    rw [Nat.gcd_comm]
    exact (ZMod.isUnit_iff_coprime a.val n).mp (by rwa [ZMod.natCast_zmod_val])
  have h (fuel k : ℕ) :
      cubicScan n (n.sqrt+1) fuel (cubicMode n x k) (3^(k+1)) = none := by
    induction fuel generalizing k with
    | zero => rfl
    | succ fuel ih =>
      obtain ⟨h1, h3⟩ := hu k
      have he : secondTrace (cubicMode n x k) ≠ -1 := by
        intro he
        have hz : (cubicMode n x k)^2 - 1 = 0 := by
          unfold secondTrace at he
          linear_combination he
        have hc := cop _ h1
        rw [hz, ZMod.val_zero, Nat.gcd_zero_right] at hc
        omega
      have hd : screenDivisor n (cubicMode n x k) = 1 := by
        rw [screenDivisor, harmonicFactor, if_neg he, secondTrace,
          show ∀ v : ZMod n, v^2 - 2 + 1 = v^2 - 1 by intro v; ring,
          cop _ h1, if_neg (by omega), cop _ h3]
      rw [cubicScan, hd, if_neg (by omega), if_neg (fun a => he a.2)]
      simpa only [cubicMode, pow_succ _ (k+1)] using ih (k+1)
  unfold cubicScreen
  split
  · exact h (aksBits n) 0
  · rfl

theorem cubicScreen_examples :
    cubicScreen 19 3 = some true ∧ cubicScreen 437 3 = some false ∧
      cubicScreen 77 3 = none ∧ cubicScreen 323 3 = some false ∧
      harmonicFactor 323 (cubicMode 323 3 1) = 17 ∧ cubicScreen 407 4 = some false ∧
      screenDivisor 407 (cubicMode 407 4 1) = 37 := by decide +kernel

end CompactDualSpectrum

#print axioms CompactDualSpectrum.cubicMode_certifies
#print axioms CompactDualSpectrum.harmonicFactor_dvd
#print axioms CompactDualSpectrum.harmonicFactor_mixed
#print axioms CompactDualSpectrum.screenDivisor_dvd
#print axioms CompactDualSpectrum.screenDivisor_preserves
#print axioms CompactDualSpectrum.cubicScreen_sound
#print axioms CompactDualSpectrum.cubicScreen_none
#print axioms CompactDualSpectrum.cubicScreen_none_of_units
#print axioms CompactDualSpectrum.cubicScreen_examples
