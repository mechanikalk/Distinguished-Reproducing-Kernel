import PrimePairedStage

/-!
# Carry-free Kronecker multiplication for X^d = 3

Use a balanced binary tree of shifts, masks and concatenations. The only
product of large packed integers is the central ordinary multiplication.
All entries are reduced modulo n before the next multiplication.
-/

namespace CompactDualSpectrum
namespace KummerPacking

open Finset

def encode (b : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, f => f 0
  | h+1, f =>
    encode b h f + (encode b h (fun i => f (2^h + i)) <<< (b * 2^h))

def decode (b : ℕ) : (h : ℕ) → ℕ → Vector ℕ (2^h)
  | 0, x => #v[x]
  | h+1, x =>
    let t := b * 2^h
    ((decode b h (x &&& (2^t - 1))) ++ decode b h (x >>> t)).cast (by rw [pow_succ, mul_two])

theorem encode_sum (b h : ℕ) (f : ℕ → ℕ) :
    encode b h f = ∑ i ∈ range (2^h), f i * (2^b)^i := by
  induction h generalizing f with
  | zero => simp [encode]
  | succ h ih =>
    rw [encode, pow_succ, mul_two, sum_range_add, ih, ih, Nat.shiftLeft_eq,
      pow_mul, sum_mul]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [pow_add, mul_assoc, mul_comm ((2^b)^i)]

theorem encode_lt {b : ℕ} (h : ℕ) {f : ℕ → ℕ} (hf : ∀ i, f i < 2^b) :
    encode b h f < 2^(b * 2^h) := by
  induction h generalizing f with
  | zero => simpa [encode] using hf 0
  | succ h ih =>
    have hu := ih (f := fun i => f (2^h + i)) (fun i => hf _)
    rw [encode, Nat.shiftLeft_eq, pow_succ, mul_two, mul_add, pow_add]
    exact lt_of_lt_of_le (Nat.add_lt_add_right (ih hf) _)
      (by rw [add_comm, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hu)

theorem decode_encode {b : ℕ} (h : ℕ) {f : ℕ → ℕ} (hf : ∀ i, f i < 2^b)
    (i : ℕ) (hi : i < 2^h) : (decode b h (encode b h f))[i] = f i := by
  induction h generalizing f i with
  | zero =>
    obtain rfl : i = 0 := by simp at hi; omega
    simp [decode, encode]
  | succ h ih =>
    have hlo := encode_lt h hf
    rw [encode, decode, Vector.getElem_cast, Vector.getElem_append, Nat.shiftLeft_eq,
      Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlo,
      Nat.shiftRight_eq_div_pow, Nat.add_mul_div_right _ _ (by positivity),
      Nat.div_eq_of_lt hlo, zero_add]
    split
    · exact ih hf _ (by assumption)
    · next he =>
      rw [pow_succ, mul_two] at hi
      rw [ih (f := fun j => f (2^h + j)) (fun _ => hf _) _ (by omega)]
      simp [Nat.add_sub_of_le (le_of_not_gt he)]

variable {n d : ℕ} [NeZero n]

def width (n d : ℕ) := 2 * (aksBits d + aksBits n)

def entry (x : Vector (ZMod n) d) (i : ℕ) : ℕ :=
  if hi : i < d then x[i].val else 0

def packed (x : Vector (ZMod n) d) := encode (width n d) (aksBits d) (entry x)

theorem width_lt (n d : ℕ) : d * (d * (n * n)) < 2^(width n d) := by
  rw [width, mul_comm 2, pow_mul, pow_add]
  have hh : d*n < 2^aksBits d * 2^aksBits n :=
    Nat.mul_lt_mul_of_lt_of_lt Nat.lt_log2_self Nat.lt_log2_self
  rw [show d * (d * (n * n)) = (d*n)^2 by ring]
  exact Nat.pow_lt_pow_left hh (by decide)

theorem entry_lt (x : Vector (ZMod n) d) (i : ℕ) : entry x i < 2^width n d := by
  have h : entry x i < n := by
    unfold entry
    split
    · exact ZMod.val_lt _
    · exact NeZero.pos _
  exact h.trans_le ((aks_bits_bound n).trans (Nat.pow_le_pow_right (by decide)
    (by unfold width; omega)))

theorem packed_lt (x : Vector (ZMod n) d) :
    packed x < 2^(width n d * 2^aksBits d) := encode_lt _ (entry_lt x)

omit [NeZero n] in
private theorem packed_sum (x : Vector (ZMod n) d) :
    packed x = ∑ i : Fin d, x[i.val].val * (2^width n d)^i.val := by
  rw [packed, encode_sum]
  have h : (∑ i ∈ range d, entry x i * (2^width n d)^i) =
      ∑ i ∈ range (2^aksBits d), entry x i * (2^width n d)^i := by
    apply sum_subset (range_mono (aks_bits_bound d))
    intro i _ hi
    simp [entry, mt mem_range.mpr hi]
  rw [← h, ← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun i _ => by simp [entry, i.isLt]

def raw (x y : Vector (ZMod n) d) (k : ℕ) : ℕ :=
  ∑ i : Fin d, ∑ j : Fin d, if i.val + j.val = k then x[i.val].val * y[j.val].val else 0

theorem raw_lt (x y : Vector (ZMod n) d) (k : ℕ) : raw x y k < 2^width n d := by
  refine lt_of_le_of_lt ?_ (width_lt n d)
  have h : (∑ _i : Fin d, ∑ _j : Fin d, n * n) = d * (d * (n * n)) := by simp
  rw [← h]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  split
  · exact Nat.mul_le_mul (ZMod.val_lt _).le (ZMod.val_lt _).le
  · exact Nat.zero_le _

omit [NeZero n] in
theorem packed_mul (x y : Vector (ZMod n) d) :
    packed x * packed y = encode (width n d) (aksBits d + 1) (raw x y) := by
  rw [packed_sum, packed_sum, encode_sum, sum_mul]
  simp only [raw, sum_mul]
  rw [sum_comm (s := range _)]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, sum_comm (s := range _)]
  refine sum_congr rfl fun j _ => ?_
  have hl : i.val + j.val < 2^(aksBits d + 1) := by
    rw [pow_succ]; have := aks_bits_bound d; omega
  simp only [ite_mul, zero_mul, sum_ite_eq, mem_range, if_pos hl]
  rw [pow_add _ i.val]
  ac_rfl


def unpackMul (x y : Vector (ZMod n) d) : Vector ℕ (2^(aksBits d + 1)) :=
  decode (width n d) (aksBits d + 1) (packed x * packed y)

theorem unpackMul_get (x y : Vector (ZMod n) d) (i : ℕ) (hi : i < 2^(aksBits d + 1)) :
    (unpackMul x y)[i] = raw x y i := by
  unfold unpackMul
  rw [packed_mul]
  exact decode_encode _ (raw_lt x y) _ hi

omit [NeZero n] in
private theorem wrap {i j k d : ℕ} (hi : i < d) (hj : j < d) (hk : k < d)
    (v : ZMod n) :
    (if i+j = k then v else 0) + (3 : ZMod n) * (if i+j = k+d then v else 0) =
      if (i+j) % d = k then v * (3 : ZMod n)^((i+j)/d) else 0 := by
  by_cases h : i+j < d
  · rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, if_neg (by omega : i+j ≠ k+d)]
    simp
  · have hq : (i+j)/d = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    have hr := Nat.mod_add_div (i+j) d
    rw [hq, mul_one] at hr
    rw [hq, pow_one, if_neg (by omega : i+j ≠ k), zero_add]
    simp only [show (i+j)%d = k ↔ i+j = k+d by omega]
    split <;> simp [mul_comm]

end KummerPacking

open KummerPacking

def kummerMul {n d : ℕ} [NeZero n] (x y : Vector (ZMod n) d) : Vector (ZMod n) d :=
  let z := unpackMul x y
  have hd : 2^(aksBits d + 1) = 2^aksBits d * 2 := pow_succ _ _
  have hb := aks_bits_bound d
  Vector.ofFn fun k =>
    (z[k.val]'(by omega) : ZMod n) + 3 * (z[k.val+d]'(by omega) : ZMod n)

theorem kummerMul_apply {n d : ℕ} [NeZero n] (x y : Vector (ZMod n) d) (k : Fin d) :
    (kummerMul x y)[k.val] = ∑ i : Fin d, ∑ j : Fin d, if (i.val + j.val) % d = k.val
      then x[i.val] * y[j.val] * (3 : ZMod n)^((i.val+j.val)/d) else 0 := by
  simp only [kummerMul, Vector.getElem_ofFn, unpackMul_get, raw,
    Nat.cast_sum, Nat.cast_ite, Nat.cast_mul, Nat.cast_zero, ZMod.natCast_zmod_val,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    KummerPacking.wrap i.isLt j.isLt k.isLt _

end CompactDualSpectrum

#print axioms CompactDualSpectrum.KummerPacking.encode_lt
#print axioms CompactDualSpectrum.KummerPacking.packed_lt
#print axioms CompactDualSpectrum.KummerPacking.packed_mul
#print axioms CompactDualSpectrum.KummerPacking.unpackMul_get
#print axioms CompactDualSpectrum.kummerMul_apply
