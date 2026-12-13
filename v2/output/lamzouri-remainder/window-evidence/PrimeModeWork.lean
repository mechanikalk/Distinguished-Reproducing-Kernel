import PrimeModeDecision
import PrimeKummerKaratsuba
import PrimeKummerGrowth

/-!
# Work model for the cubic screen and one-shift attempt

The model charges bit passes with fixed implementation constants suppressed.
It includes balanced packing and unpacking, a proved Karatsuba alternative
for the packed product, schoolbook reduction per slot, capped perfect-power
tests, and scalar work. It excludes the general fallback. The count is a
mathematical schedule, not the runtime of the Lean interpreter or GMP.
-/

namespace CompactDualSpectrum
open KummerPacking Filter

/-- A pass over each level, including the leaves. -/
def packPass (b : ℕ) : ℕ → ℕ
  | 0 => b
  | h+1 => 2 * packPass b h + b * 2^(h+1)

theorem packPass_eq (b h : ℕ) : packPass b h = (h+1) * b * 2^h := by
  induction h with
  | zero => simp [packPass]
  | succ h ih => rw [packPass, ih, pow_succ]; ring

def packedDepth (n : ℕ) := 3 * (aksBits n).log2 + 7

private theorem mode_width {n d : ℕ} (hd : 0 < d) (hu : d ≤ (aksBits n)^2) :
    aksBits d ≤ 2 * aksBits n ∧ width n d ≤ 6 * aksBits n ∧ 2^aksBits d ≤ 2*(aksBits n)^2 := by
  have ha : d.log2 < 2 * aksBits n := by
    apply (Nat.log2_lt hd.ne').mpr
    rw [mul_comm, pow_mul]
    exact hu.trans_lt (Nat.pow_lt_pow_left Nat.lt_two_pow_self (by decide))
  have hb := (Nat.log2_self_le hd.ne').trans hu
  unfold width
  rw [show aksBits d = d.log2 + 1 by rfl, pow_succ]
  omega

theorem packedDepth_bound {n d : ℕ} (hd : 0 < d) (hu : d ≤ (aksBits n)^2) :
    width n d * 2^aksBits d ≤ 2^packedDepth n := by
  obtain ⟨_, hw, hp⟩ := mode_width hd hu
  let L := aksBits n
  let h := L.log2
  have hl : L ≤ 2^h * 2 := by rw [← pow_succ]; exact Nat.lt_log2_self.le
  calc
    _ ≤ 6*L * (2*L^2) := Nat.mul_le_mul hw hp
    _ = 12 * L^3 := by ring
    _ ≤ 12 * (2^h * 2)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _)
    _ = 96 * (2^h)^3 := by ring
    _ ≤ 128 * (2^h)^3 := Nat.mul_le_mul_right _ (by decide)
    _ = 2^packedDepth n := by
      change _ = 2^(3*h+7)
      rw [pow_add, mul_comm 3, pow_mul]
      ring

/-- Each packed product in the branch can be evaluated at this depth.
The equality covers the returned product and the counter. -/
theorem packed_karatsuba {n d : ℕ} [NeZero n] (hd : 0 < d) (hu : d ≤ (aksBits n)^2)
    (x y : Vector (ZMod n) d) :
    kummerKara (packedDepth n) (packed x) (packed y) =
      (packed x * packed y, kummerKaraCost (packedDepth n)) := by
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) (packedDepth_bound hd hu)
  exact kummerKara_spec ((packed_lt x).trans_le h) ((packed_lt y).trans_le h)

/-- Two encodings, one double-length decoding, and two reductions per slot.
The square-width charge absorbs the linear wrap and shift-add operations. -/
def modePackingWork (n d : ℕ) :=
  2 * packPass (width n d) (aksBits d) + packPass (width n d) (aksBits d + 1) +
    2*d*(width n d)^2

theorem modePackingWork_le {n d : ℕ} (hd : 0 < d) (hu : d ≤ (aksBits n)^2) :
    modePackingWork n d ≤ 240 * (aksBits n)^4 := by
  obtain ⟨ha, hw, hp⟩ := mode_width hd hu
  let L := aksBits n
  have hL : 1 ≤ L := Nat.succ_pos _
  have h1 : (aksBits d + 1) ≤ 3 * L := by change aksBits d ≤ 2 * L at ha; omega
  have h2 : (aksBits d + 1 + 1) ≤ 4 * L := by omega
  have h3 : 2^(aksBits d + 1) ≤ 4 * L^2 := by
    rw [pow_succ]
    change 2^aksBits d ≤ 2*L^2 at hp
    omega
  rw [modePackingWork, packPass_eq, packPass_eq]
  calc
    _ ≤ 2 * (3*L * (6*L) * (2*L^2)) + 4*L * (6*L) * (4*L^2) + 2*L^2*(6*L)^2 :=
      Nat.add_le_add (Nat.add_le_add
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul h1 hw) hp))
        (Nat.mul_le_mul (Nat.mul_le_mul h2 hw) h3))
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ hu) (Nat.pow_le_pow_left hw _))
    _ = 240 * L^4 := by ring

/-- Charge L steps of at most two gcds, each at cubic cost by ordinary
Euclidean division. Three binary scalar powers (including the trivial base
case) and initialization get a cubic budget. The perfect-power and packed
product counts come from the executable routines. Even short-circuit exits
are charged for the full schedule. -/
def modeAttemptWork (n : ℕ) :=
  let L := aksBits n
  let d := kummerDegree n
  let squares := if h : n ≠ 0 then
      letI : NeZero n := ⟨h⟩
      kummerConvolutions n d
    else 0
  2 * L^4 + 3 * L^3 + (kummerPowerFree n).2 * L^2 +
    squares * (modePackingWork n d + kummerKaraCost (packedDepth n))

private theorem mode_budget_aux (L : ℕ) (hL : 1 ≤ L) :
    2 * L^4 + 3 * L^3 + 2 * L^3 * L^2 +
      L * (240 * L^4 + 3 * 3^(3 * L.log2 + 7)) ≤ 22000 * 54^L.log2 := by
  let h := L.log2
  have hu : L ≤ 2^h * 2 := by rw [← pow_succ]; exact Nat.lt_log2_self.le
  have h5 : L^5 ≤ 32 * 54^h := by
    calc
      L^5 ≤ (2^h * 2)^5 := Nat.pow_le_pow_left hu _
      _ = 32 * 32^h := by rw [mul_pow, ← pow_mul, Nat.mul_comm h, pow_mul]; ring
      _ ≤ 32 * 54^h := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
  have hc : L * (3 * 3^(3*h+7)) ≤ 13122 * 54^h := by
    apply (Nat.mul_le_mul_right _ hu).trans
    rw [pow_add, pow_mul, show (54 : ℕ) = 2*3^3 by decide, mul_pow]
    exact le_of_eq (by ring)
  have h4 := Nat.pow_le_pow_right hL (show 4 ≤ 5 by decide)
  have h3 := Nat.pow_le_pow_right hL (show 3 ≤ 5 by decide)
  change _ + L * (240 * L^4 + 3 * 3^(3*h + 7)) ≤ 22000 * 54^h
  rw [mul_add L, show L * (240 * L^4) = 240*L^5 by ring,
    show 2 * L^3 * L^2 = 2 * L^5 by ring]
  omega

theorem modeAttemptWork_bound (n : ℕ) (h32 : 32 ≤ aksBits n) :
    modeAttemptWork n ≤ 22000 * 54^(aksBits n).log2 := by
  have hn : n ≠ 0 := by intro he; subst n; exact (by decide : ¬ 32 ≤ aksBits 0) h32
  letI : NeZero n := ⟨hn⟩
  obtain ⟨hd, _, hu⟩ := kummerDegree_bounds h32
  have hp := modePackingWork_le (by omega : 0 < kummerDegree n) hu
  have hs : kummerConvolutions n (kummerDegree n) ≤ aksBits n :=
    (kummerConvolutions_le_log2 _ _).trans (Nat.le_succ _)
  simp only [modeAttemptWork, dif_pos hn]
  exact le_trans (Nat.add_le_add
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (kummerPowerFree_le n)) _)
    (Nat.mul_le_mul hs (Nat.add_le_add hp (kummerKaraCost_le _))))
    (mode_budget_aux (aksBits n) (by omega))

theorem modeAttemptWork_subsix :
    Tendsto (fun n : ℕ => (modeAttemptWork n : ℝ) / (aksBits n : ℝ)^6) atTop (nhds 0) :=
  kummer_subsix _ _ modeAttemptWork_bound

/-- A decision and an explicit sub-sixth-power estimate on the covered
inputs. The sixth power avoids real exponents and rounding conventions. -/
theorem modeAttempt_decides_with_bound {n : ℕ} (hn : 1 < n) (h32 : 32 ≤ aksBits n)
    (hm : n % 12 = 5) (hd : kummerDegree n ∣ n - 1) :
    (∃ b : Bool, modeAttempt n = some b ∧ (b = true ↔ n.Prime)) ∧
    modeAttemptWork n ^ 6 ≤ 22000 ^ 6 * aksBits n ^ 35 :=
  ⟨modeAttempt_complete hn h32 hm hd, kummer_power35 _ _ modeAttemptWork_bound n h32⟩

end CompactDualSpectrum

#print axioms CompactDualSpectrum.packPass_eq
#print axioms CompactDualSpectrum.packedDepth_bound
#print axioms CompactDualSpectrum.packed_karatsuba
#print axioms CompactDualSpectrum.modePackingWork_le
#print axioms CompactDualSpectrum.modeAttemptWork_bound
#print axioms CompactDualSpectrum.modeAttemptWork_subsix
#print axioms CompactDualSpectrum.modeAttempt_decides_with_bound
