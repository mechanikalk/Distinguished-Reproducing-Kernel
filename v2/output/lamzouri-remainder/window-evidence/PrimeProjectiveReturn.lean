import PrimeScalarLine

/-!
# Projective return times of a norm-one phase

Unit multiples represent the same direction over the finite local ring.
For a primitive pair, equality of projective classes at a given iterate
forces equality of the pairs and the return multiplier is one. Equality
of return times still holds for the quotient of all pairs by unit scaling.
-/

namespace CompactDualSpectrum.PrimeDistance

variable {r : ℕ}

def scalePair (t : ScalarRing r) (w : ScalarRing r × ScalarRing r) :=
  (t*w.1,t*w.2)

def UnitRelated (x y : ScalarRing r × ScalarRing r) : Prop :=
  ∃ t : ScalarRing r, IsUnit t ∧ y = scalePair t x

def PrimitivePair (w : ScalarRing r × ScalarRing r) : Prop :=
  IsUnit w.1 ∨ IsUnit w.2

theorem scalar_turn_scale (u v t : ScalarRing r) (w : ScalarRing r × ScalarRing r) :
    scalarTurn u v (scalePair t w) = scalePair t (scalarTurn u v w) := by
  simp only [scalarTurn,scalePair]
  congr 1 <;> ring

theorem scalar_turn_iterate_scale (u v t : ScalarRing r)
    (w : ScalarRing r × ScalarRing r) (k : ℕ) :
    (scalarTurn u v)^[k] (scalePair t w) = scalePair t ((scalarTurn u v)^[k] w) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ',Function.comp_apply,Function.comp_apply,ih,
      scalar_turn_scale]

theorem unit_related_iterate (u v : ScalarRing r) {x y : ScalarRing r × ScalarRing r}
    (h : UnitRelated x y) (k : ℕ) :
    UnitRelated ((scalarTurn u v)^[k] x) ((scalarTurn u v)^[k] y) := by
  obtain ⟨t,ht,rfl⟩ := h
  exact ⟨t,ht,scalar_turn_iterate_scale u v t x k⟩

theorem return_scale_fixed {u v t : ScalarRing r}
    (hn : u^2 + 3*v^2 = 1) (hu : modThree r u = 1)
    (w : ScalarRing r × ScalarRing r) (k : ℕ)
    (he : (scalarTurn u v)^[k] w = scalePair t w) : scalePair t w = w := by
  obtain ⟨a,b⟩ := w
  obtain ⟨s,z,hsz,hs,hk⟩ := scalar_turn_iterate hn hu k
  have h : scalarTurn s z (1*a,1*b) = (t*a,t*b) := by
    rw [hk] at he
    rw [one_mul,one_mul]
    exact he
  obtain ⟨h₁,h₂⟩ := finite_scalar_line hsz hs (congrArg Prod.fst h) (congrArg Prod.snd h)
  exact Prod.ext (h₁.symm.trans (one_mul a)) (h₂.symm.trans (one_mul b))

/-- No iterate becomes a return merely by quotienting by unit scales. -/
theorem projective_return_iff {u v : ScalarRing r}
    (hn : u^2 + 3*v^2 = 1) (hu : modThree r u = 1)
    (w : ScalarRing r × ScalarRing r) (k : ℕ) :
    UnitRelated w ((scalarTurn u v)^[k] w) ↔ (scalarTurn u v)^[k] w = w := by
  constructor
  · rintro ⟨t,_,he⟩
    exact he.trans (return_scale_fixed hn hu w k he)
  · intro h
    exact ⟨1,isUnit_one,by rw [h]; simp [scalePair]⟩

theorem primitive_return_multiplier {u v t : ScalarRing r}
    (hn : u^2 + 3*v^2 = 1) (hu : modThree r u = 1)
    (w : ScalarRing r × ScalarRing r) (hw : PrimitivePair w) (k : ℕ)
    (he : (scalarTurn u v)^[k] w = scalePair t w) : t = 1 := by
  have h := return_scale_fixed hn hu w k he
  rcases hw with h₁|h₂
  · exact h₁.mul_right_cancel ((congrArg Prod.fst h).trans (one_mul w.1).symm)
  · exact h₂.mul_right_cancel ((congrArg Prod.snd h).trans (one_mul w.2).symm)

end CompactDualSpectrum.PrimeDistance

#print axioms CompactDualSpectrum.PrimeDistance.scalar_turn_scale
#print axioms CompactDualSpectrum.PrimeDistance.scalar_turn_iterate_scale
#print axioms CompactDualSpectrum.PrimeDistance.unit_related_iterate
#print axioms CompactDualSpectrum.PrimeDistance.return_scale_fixed
#print axioms CompactDualSpectrum.PrimeDistance.projective_return_iff
#print axioms CompactDualSpectrum.PrimeDistance.primitive_return_multiplier

