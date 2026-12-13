import PrimeOrbitFibers
import PrimeCompressedAction
import PrimeProjectiveReturn
import PrimeProjectiveSolinas

/-!
# Orbit labels, projective directions and preservation of scalar action

The label f need not lift to a compatible choice of coordinates. The
negative results assume either compatibility with coordinate tripling
or deterministic advancement by one generator at each precision.
-/

namespace CompactDualSpectrum.PrimeDistance

/-- Full Frobenius-orbit labels are injective on the distinct scalar
multiples of any one direction before taking the projective quotient. -/
theorem scalar_labels {r : ℕ} {S : Type*}
    (q : ScalarRing r × ScalarRing r → S) {u v : ScalarRing r}
    (hn : u^2 + 3*v^2 = 1) (hu : modThree r u = 1)
    (h : ∀ x y, q x = q y → ∃ k : ℕ, (scalarTurn u v)^[k] x = y)
    (w : ScalarRing r × ScalarRing r) (m n : ScalarRing r) :
    q (scalePair m w) = q (scalePair n w) ↔ scalePair m w = scalePair n w := by
  refine ⟨fun he => ?_,congrArg q⟩
  obtain ⟨ha,hb⟩ := (scalar_orbit_iff hn hu w.1 w.2 m n).mp (h _ _ he)
  exact Prod.ext ha hb

/-- Passing to a direction forgets all unit scalars, even before
further compressing Frobenius cycles. -/
theorem projective_labels {r : ℕ} {S : Type*}
    (q : ScalarRing r × ScalarRing r → S)
    (h : ∀ x y, UnitRelated x y → q x = q y)
    (w : ScalarRing r × ScalarRing r) (m n : ScalarRing r)
    (hm : IsUnit m) (hn : IsUnit n) :
    q (scalePair m w) = q (scalePair n w) :=
  (h w _ ⟨m,hm,rfl⟩).symm.trans (h w _ ⟨n,hn,rfl⟩)

/-- An arbitrary deterministic step law at every precision still cannot
move a nonconstant family of these orbit labels around a prime cycle
of length greater than nine. -/
theorem orbit_tower_constant {A : Type*} [AddCommGroup A]
    (hp : (Nat.card A).Prime) (hs : 9 < Nat.card A) {g : A} (hg : g ≠ 0)
    (S : ℕ → Type*) (drop : ∀ r, S (r+1) → S r)
    (q : ∀ r, QuadraticDigits r → S r)
    (F : ∀ r, QuadraticDigits r → QuadraticDigits r)
    (onto : ∀ r, Function.Surjective (q r))
    (project : ∀ r x, drop r (q (r+1) x) = q r (reducePair r x))
    (equiv : ∀ r, Function.Semiconj (reducePair r) (F (r+1)) (F r))
    (orbit : ∀ r x y, q r x = q r y → ∃ k : ℕ, (F r)^[k] x = y)
    (inv : ∀ r x, q r (F r x) = q r x)
    (f : ∀ r, A → S r)
    (compatible : ∀ r x, drop r (f (r+1) x) = f r x)
    (advance : ∀ r x y, f r x = f r y → f r (x+g) = f r (y+g)) :
    ∀ r x, f r x = f r 0 := by
  letI : ∀ r, Finite (S r) := fun r => Finite.of_surjective _ (onto r)
  have hc : Nat.card (S 0) < Nat.card A := by
    have h := Nat.card_le_card_of_surjective _ (onto 0)
    rw [Nat.card_prod,Nat.card_eq_fintype_card (α := ZMod (3^0)),ZMod.card] at h
    exact lt_of_le_of_lt (h.trans (by decide : 3^0 * 3^0 ≤ 9)) hs
  refine bounded_tower_constant hp hg drop hc ?_ f compatible advance
  intro r y
  exact lt_of_le_of_lt (orbit_pair_bound r (drop r) (q r) (q (r+1)) (F r) (F (r+1))
    (onto r) (onto (r+1)) (project r) (equiv r) (orbit r) (inv (r+1)) y) hs

/-- NIST group order as a numerical annihilator, without needing a
primality proof for the tripling obstruction. -/
theorem p256_tripling {A S : Type*} [AddCommGroup A]
    (hA : ∀ x : A, Solinas.groupOrder.toNat • x = 0)
    (r : ℕ) (q : Plane r → S) (f : A → S)
    (hlift : ∀ x, ∃ v, f x = q v)
    (hstep : ∀ x v, f x = q v → f ((3:ℕ) • x) = q ((3:ℕ) • v)) :
    ∀ x, f x = q 0 :=
  chart_tripling Solinas.primary_residues.2.2.2.2.2 hA r q f hlift hstep

end CompactDualSpectrum.PrimeDistance

#print axioms CompactDualSpectrum.PrimeDistance.scalar_labels
#print axioms CompactDualSpectrum.PrimeDistance.projective_labels
#print axioms CompactDualSpectrum.PrimeDistance.orbit_tower_constant
#print axioms CompactDualSpectrum.PrimeDistance.p256_tripling

