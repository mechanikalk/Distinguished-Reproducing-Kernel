import PrimeReadoutDegree
import PrimeReadoutParity
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# The degree required to assign canonical integer labels to the Fourier points

Only the forward map appears. The conclusion is necessary for a single
polynomial quotient that is regular on every input, including the identity.
It places no restriction on general algorithms with branching or tables.
-/

noncomputable section
namespace CompactDualSpectrum.Readout

open CompactDualSpectrum.GridComparison
open CompactDualSpectrum.Transport (basePoint base_order card_points base_generates)

local instance : Fact pR.Prime := ⟨p256_field_prime⟩
local instance : NeZero nR := ⟨by decide +kernel⟩

/-- The fixed forward parametrization, indexed by residues. -/
def forward : ZMod nR ≃+ P256.E.Point :=
  zmodAddEquivOfGenerator (g := basePoint)
    (by rw [base_generates]; exact fun _ => AddSubgroup.mem_top _) card_points

theorem forward_generator : forward 1 = basePoint :=
  zmodAddEquivOfGenerator_apply_one _ _

theorem forward_nat (k : ℕ) : forward (k : ZMod nR) = k • basePoint := by
  rw [← forward_generator, ← map_nsmul, nsmul_eq_mul, mul_one]

theorem forward_val (k : ZMod nR) : forward k = k.val • basePoint := by
  rw [← forward_nat, ZMod.natCast_zmod_val]

theorem encoded_injective : Function.Injective (Seventy.encoded ∘ forward) :=
  Seventy.encoded_injective.comp forward.injective

/-- Every element of the image has exactly one residue label. -/
theorem unique_label (P : P256.E.Point) :
    ∃! k : ZMod nR, Seventy.encoded (forward k) = Seventy.encoded P := by
  obtain ⟨k,rfl⟩ := forward.surjective P
  exact ⟨k,rfl,fun _ h => encoded_injective h⟩

abbrev Form := MvPolynomial (Fin 70) ℂ

def u (k : ZMod nR) : ℂ := k.val

theorem opposite_sum (k : ZMod nR) (hk : k ≠ 0) : u k + u (-k) = (nR : ℂ) := by
  letI : NeZero k := ⟨hk⟩
  unfold u
  rw [ZMod.val_neg_of_ne_zero, ← Nat.cast_add, Nat.add_sub_of_le (ZMod.val_lt k).le]

/-- The response parameter is rational even though the coordinates are complex. -/
def parameter (k : ZMod nR) : ℚ := Direct.signed 2 (Direct.raw (forward k))

theorem parameter_injective : Function.Injective parameter :=
  (Direct.signed_injective 2).comp forward.injective

/-- The chosen representative of the projective point is the output of
the unnormalized seventy-mode transform. -/
def tuple (k : ZMod nR) : Fin 70 → ℂ := Seventy.vector (forward k)

theorem parity_parameter (P Q : Polynomial ℂ)
    (hq : ∀ k, Q.eval (parameter k : ℂ) ≠ 0)
    (hr : ∀ k, P.eval (parameter k : ℂ) = u k * Q.eval (parameter k : ℂ)) :
    nR - 1 ≤ max P.natDegree Q.natDegree + Q.natDegree := by
  have ht : Function.Injective (fun k => (parameter k : ℂ)) :=
    Rat.cast_injective.comp parameter_injective
  have h0 : (parameter 0 : ℂ) = 0 := by
    simp [parameter, Direct.signed, Direct.raw]
  have hn (k : ZMod nR) : (parameter (-k) : ℂ) = -(parameter k : ℂ) := by
    simp only [parameter, map_neg, Direct.signed_neg, Rat.cast_neg]
  have h := parity_bound _ ht h0 hn u (by simp [u]) (nR : ℂ)
    (Nat.cast_ne_zero.mpr (NeZero.ne nR)) opposite_sum P Q hq hr
  rwa [Nat.card_eq_fintype_card, ZMod.card] at h

theorem integer_degree (A B : Form)
    (hb : ∀ k, MvPolynomial.eval (tuple k) B ≠ 0)
    (hr : ∀ k, MvPolynomial.eval (tuple k) A = u k * MvPolynomial.eval (tuple k) B) :
    nR - 1 ≤ 69 * (max A.totalDegree B.totalDegree + B.totalDegree) := by
  obtain ⟨P,hp,ep⟩ := pullback A
  obtain ⟨Q,hq,eq⟩ := pullback B
  have he (k : ZMod nR) : Q.eval (parameter k : ℂ) = MvPolynomial.eval (tuple k) B :=
    eq (forward k)
  have hf (k : ZMod nR) : P.eval (parameter k : ℂ) = MvPolynomial.eval (tuple k) A :=
    ep (forward k)
  have low := parity_parameter P Q (fun k => by rw [he]; exact hb k)
    (fun k => by rw [he, hf, hr])
  omega

theorem integer_degree_uniform (A B : Form)
    (hb : ∀ k, MvPolynomial.eval (tuple k) B ≠ 0)
    (hr : ∀ k, MvPolynomial.eval (tuple k) A = u k * MvPolynomial.eval (tuple k) B) :
    nR - 1 ≤ 138 * max A.totalDegree B.totalDegree := by
  have h := integer_degree A B hb hr
  omega

theorem integer_polynomial (A : Form) (h : ∀ k, MvPolynomial.eval (tuple k) A = u k) :
    nR - 1 ≤ 69 * A.totalDegree := by
  have h' := integer_degree A 1 (by simp) (by simpa using h)
  simpa using h'

#print axioms forward_nat
#print axioms forward_val
#print axioms unique_label
#print axioms opposite_sum
#print axioms parity_parameter
#print axioms integer_degree
#print axioms integer_degree_uniform
#print axioms integer_polynomial

end CompactDualSpectrum.Readout

