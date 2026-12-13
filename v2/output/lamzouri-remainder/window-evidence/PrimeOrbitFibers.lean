import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Logic.Function.Iterate

/-!
# Children of a compressed orbit

Fix any representative of a parent orbit. Every child orbit has a
representative projecting to that one parent, because reduction commutes
with iteration. The compressed fiber therefore has at most as many elements
as the raw fiber above any single representative.
-/

namespace CompactDualSpectrum.PrimeDistance

section

variable {A B C D : Type*} [Finite B]

/-- A single raw fiber maps onto the compressed fiber above its label. -/
theorem orbit_fiber_le (p : B → A) (pc : D → C) (qA : A → C) (qB : B → D)
    (F : A → A) (G : B → B) (hb : Function.Surjective qB)
    (hproj : ∀ x, pc (qB x) = qA (p x))
    (hequiv : Function.Semiconj p G F)
    (hreturn : ∀ x y, qA x = qA y → ∃ k : ℕ, F^[k] x = y)
    (hinv : ∀ x, qB (G x) = qB x) (a : A) :
    Nat.card {d : D // pc d = qA a} ≤ Nat.card {b : B // p b = a} := by
  let f : {b : B // p b = a} → {d : D // pc d = qA a} :=
    fun b => ⟨qB b.val, (hproj b.val).trans (congrArg qA b.property)⟩
  have hall (x : B) (k : ℕ) : qB (G^[k] x) = qB x := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', hinv, ih]
  apply Nat.card_le_card_of_surjective f
  rintro ⟨d, hd⟩
  obtain ⟨b, rfl⟩ := hb d
  obtain ⟨k, hk⟩ := hreturn (p b) a ((hproj b).symm.trans hd)
  have hp : p (G^[k] b) = a := (hequiv.iterate_right k b).trans hk
  exact ⟨⟨_,hp⟩, Subtype.ext (hall b k)⟩

theorem orbit_fiber_bound {N : ℕ} (p : B → A) (pc : D → C)
    (qA : A → C) (qB : B → D) (F : A → A) (G : B → B)
    (ha : Function.Surjective qA) (hb : Function.Surjective qB)
    (hproj : ∀ x, pc (qB x) = qA (p x))
    (hequiv : Function.Semiconj p G F)
    (hreturn : ∀ x y, qA x = qA y → ∃ k : ℕ, F^[k] x = y)
    (hinv : ∀ x, qB (G x) = qB x)
    (hsize : ∀ a, Nat.card {b : B // p b = a} ≤ N) (c : C) :
    Nat.card {d : D // pc d = c} ≤ N := by
  obtain ⟨a, rfl⟩ := ha c
  exact (orbit_fiber_le p pc qA qB F G hb hproj hequiv hreturn hinv a).trans (hsize a)

end

abbrev QuadraticDigits (r : ℕ) := ZMod (3^r) × ZMod (3^r)

/-- Drop one ternary digit from each of the two coordinates. -/
def reducePair (r : ℕ) : QuadraticDigits (r+1) →+ QuadraticDigits r :=
  let pr := (ZMod.castHom (pow_dvd_pow 3 (Nat.le_succ r)) (ZMod (3^r))).toAddMonoidHom
  pr.prodMap pr

theorem reducePair_surjective (r : ℕ) : Function.Surjective (reducePair r) := by
  have hs := ZMod.castHom_surjective (pow_dvd_pow 3 (Nat.le_succ r))
  rintro ⟨x,y⟩
  obtain ⟨u,hu⟩ := hs x
  obtain ⟨v,hv⟩ := hs y
  exact ⟨(u,v), Prod.ext hu hv⟩

private theorem pair_card (r : ℕ) : Nat.card (QuadraticDigits r) = 9^r := by
  rw [Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card, ← mul_pow]
  rfl

/-- The raw number of children is exactly nine at every level. -/
theorem reducePair_card (r : ℕ) (a : QuadraticDigits r) :
    Nat.card {b : QuadraticDigits (r+1) // reducePair r b = a} = 9 := by
  obtain ⟨b,rfl⟩ := reducePair_surjective r a
  have hf := Nat.card_congr ((reducePair r).fiberEquivKer b)
  have hq := Nat.card_congr
    (QuotientAddGroup.quotientKerEquivOfSurjective (reducePair r) (reducePair_surjective r)).toEquiv
  have hc := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (reducePair r).ker
  rw [hq, pair_card, pair_card] at hc
  conv_lhs at hc => rw [pow_succ]
  exact hf.trans (Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < (9:ℕ)) r) hc.symm)

theorem orbit_pair_bound {C D : Type*} (r : ℕ) (pc : D → C)
    (qA : QuadraticDigits r → C) (qB : QuadraticDigits (r+1) → D)
    (F : QuadraticDigits r → QuadraticDigits r)
    (G : QuadraticDigits (r+1) → QuadraticDigits (r+1))
    (ha : Function.Surjective qA) (hb : Function.Surjective qB)
    (hproj : ∀ x, pc (qB x) = qA (reducePair r x))
    (hequiv : Function.Semiconj (reducePair r) G F)
    (hreturn : ∀ x y, qA x = qA y → ∃ k : ℕ, F^[k] x = y)
    (hinv : ∀ x, qB (G x) = qB x) (c : C) :
    Nat.card {d : D // pc d = c} ≤ 9 :=
  orbit_fiber_bound (reducePair r) pc qA qB F G ha hb hproj hequiv hreturn hinv
    (fun a => (reducePair_card r a).le) c

end CompactDualSpectrum.PrimeDistance

#print axioms CompactDualSpectrum.PrimeDistance.orbit_fiber_le
#print axioms CompactDualSpectrum.PrimeDistance.orbit_fiber_bound
#print axioms CompactDualSpectrum.PrimeDistance.reducePair_surjective
#print axioms CompactDualSpectrum.PrimeDistance.reducePair_card
#print axioms CompactDualSpectrum.PrimeDistance.orbit_pair_bound
