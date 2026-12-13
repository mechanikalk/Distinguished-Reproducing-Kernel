import PrimeKummerPack

/-!
# Karatsuba multiplication for packed inputs

The difference form keeps all three recursive products at half the
parent width. The counter charges a unit for each single-bit product
and a linear pass of the input width for the local work at each
internal node. This model suppresses a fixed constant per pass.
-/

namespace CompactDualSpectrum

private def karaSign (x z : ℤ) : ℤ := if x < 0 then -z else z

private def karaCross (dx dy : ℤ) (lo hi diff : ℕ) : ℕ :=
  ((lo : ℤ) + hi - karaSign dx (karaSign dy diff)).toNat

/-- Multiplication of two inputs of at most 2^h bits, plus the pass counter. -/
def kummerKara (h x y : ℕ) : ℕ × ℕ :=
  match h with
  | 0 => ((x % 2) * (y % 2), 1)
  | h + 1 =>
    let t : ℕ := 1 <<< h
    let mask : ℕ := (1 <<< t) - 1
    let u := x &&& mask
    let v := x >>> t
    let r := y &&& mask
    let s := y >>> t
    let dx := (u : ℤ) - v
    let dy := (r : ℤ) - s
    let lo := kummerKara h u r
    let hi := kummerKara h v s
    let diff := kummerKara h dx.natAbs dy.natAbs
    let cross := karaCross dx dy lo.1 hi.1 diff.1
    (lo.1 + (cross <<< t) + (hi.1 <<< (t + t)), lo.2 + hi.2 + diff.2 + (t + t))

def kummerKaraCost : ℕ → ℕ
  | 0 => 1
  | h + 1 => 3 * kummerKaraCost h + 2 ^ (h + 1)

private theorem karaSign_mul (x z : ℤ) : karaSign x ((x.natAbs : ℤ) * z) = x * z := by
  unfold karaSign
  split
  · rw [show (x.natAbs : ℤ) = -x by omega, neg_mul, neg_neg]
  · rw [show (x.natAbs : ℤ) = x by omega]

private theorem karaSign_prod (x y : ℤ) :
    karaSign x (karaSign y (x.natAbs * y.natAbs : ℕ)) = x * y := by
  rw [Int.natCast_mul, mul_comm, karaSign_mul, mul_comm y, karaSign_mul]

/-- The signed subtraction gives the nonnegative sum of the mixed products. -/
private theorem karaCross_eq (u v r s : ℕ) :
    karaCross ((u : ℤ) - v) ((r : ℤ) - s) (u * r) (v * s)
      (((u : ℤ) - v).natAbs * ((r : ℤ) - s).natAbs) = u * s + v * r := by
  rw [karaCross, karaSign_prod]
  have he : ((u * r : ℕ) : ℤ) + (v * s : ℕ) - ((u : ℤ) - v) * ((r : ℤ) - s) =
      ((u * s + v * r : ℕ) : ℤ) := by push_cast; ring
  rw [he, Int.toNat_natCast]

private theorem karaMerge (x y t : ℕ) :
    x % 2^t * (y % 2^t) +
      ((x % 2^t * (y / 2^t) + x / 2^t * (y % 2^t)) <<< t) +
      ((x / 2^t * (y / 2^t)) <<< (t + t)) = x * y := by
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, pow_add]
  calc
    _ = (x % 2^t + 2^t * (x / 2^t)) * (y % 2^t + 2^t * (y / 2^t)) := by ring
    _ = x * y := by rw [Nat.mod_add_div, Nat.mod_add_div]

private theorem karaDiff_lt {u v b : ℕ} (hu : u < b) (hv : v < b) :
    ((u : ℤ) - v).natAbs < b := by
  omega

theorem kummerKara_spec {h x y : ℕ} (hx : x < 2 ^ (2 ^ h)) (hy : y < 2 ^ (2 ^ h)) :
    kummerKara h x y = (x * y, kummerKaraCost h) := by
  induction h generalizing x y with
  | zero =>
    rw [kummerKara, kummerKaraCost, Nat.mod_eq_of_lt (show x < 2 from hx),
      Nat.mod_eq_of_lt (show y < 2 from hy)]
  | succ h ih =>
    have high {z : ℕ} (hz : z < 2 ^ (2 ^ (h + 1))) : z / 2^(2^h) < 2^(2^h) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      rwa [pow_succ, mul_two, pow_add] at hz
    have low (z : ℕ) : z % 2^(2^h) < 2^(2^h) := Nat.mod_lt _ (by positivity)
    have diff {z : ℕ} (hz : z < 2 ^ (2 ^ (h + 1))) := karaDiff_lt (low z) (high hz)
    rw [kummerKara]
    simp only [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow,
      ih (low x) (low y), ih (high hx) (high hy), ih (diff hx) (diff hy), karaCross_eq,
      kummerKaraCost]
    exact Prod.ext (karaMerge _ _ _) (by dsimp only; rw [pow_succ]; omega)

theorem kummerKaraCost_eq (h : ℕ) : kummerKaraCost h + 2 ^ (h + 1) = 3 * 3 ^ h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [kummerKaraCost, pow_succ 2 (h + 1), pow_succ 3 h]
    omega

theorem kummerKaraCost_le (h : ℕ) : kummerKaraCost h ≤ 3 * 3 ^ h := by
  rw [← kummerKaraCost_eq]
  exact Nat.le_add_right _ _

end CompactDualSpectrum

#print axioms CompactDualSpectrum.kummerKara_spec
#print axioms CompactDualSpectrum.kummerKaraCost_eq
#print axioms CompactDualSpectrum.kummerKaraCost_le
