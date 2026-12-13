import PrimeK3Fibres

/-!
# A point-count identity for the whole pencil

The geometric inputs are the intersection types of a rational line with
a smooth plane cubic, the projective-plane incidence axioms, and the two
exceptional curves above the one rational cusp. The line counts below are
proved by double counting with no point-count oracle for the companions.
-/

namespace CompactDualSpectrum.GridComparison.P256.K3Count

/-- A transverse line with zero, one, or three rational intersections
has respectively two, zero, or two rational orientations. A tangent
has a single orientation, with one or two distinct rational points. -/
def LineType (r τ sheets : ℤ) : Prop :=
  (r = 0 ∧ τ = 0 ∧ sheets = 2) ∨ (r = 1 ∧ τ = 0 ∧ sheets = 0) ∨
  (r = 3 ∧ τ = 0 ∧ sheets = 2) ∨ (r = 2 ∧ τ = 1 ∧ sheets = 1) ∨
  (r = 1 ∧ τ = 1 ∧ sheets = 1)

theorem sheets_eq (r τ s : ℤ) (h : LineType r τ s) :
    s = r*r - 3*r + 2 + τ := by
  rcases h with (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩)
    <;> decide

variable {L P : Type*} [Fintype L] [Fintype P]

def hits (i : L → P → ℤ) (l : L) : ℤ := ∑ x, i l x

theorem first_moment (p : ℤ) (i : L → P → ℤ)
    (hp : ∀ x, ∑ l, i l x = p+1) :
    ∑ l, hits i l = (Fintype.card P : ℤ)*(p+1) := by
  unfold hits
  rw [Finset.sum_comm]
  simp [hp]

theorem second_moment (p : ℤ) (i : L → P → ℤ)
    (hi : ∀ l x, i l x * i l x = i l x)
    (hp : ∀ x, ∑ l, i l x = p+1)
    (hu : ∀ x y, x ≠ y → ∑ l, i l x * i l y = 1) :
    ∑ l, hits i l * hits i l = (Fintype.card P : ℤ)*((Fintype.card P : ℤ)+p) := by
  classical
  have hxy (x y : P) : ∑ l, i l x * i l y = 1 + if x = y then p else 0 := by
    by_cases h : x = y
    · subst y
      simp [hi, hp, add_comm]
    · simp [hu x y h, h]
  calc
    _ = ∑ l, ∑ x, ∑ y, i l x * i l y := by
      apply Finset.sum_congr rfl
      intro l _
      unfold hits
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]
    _ = ∑ x, ∑ y, ∑ l, i l x * i l y := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = _ := by simp [hxy, Finset.sum_add_distrib]

/-- The count of the singular double plane. Each rational tangent is
counted once, including the flex tangent at the origin. -/
theorem quotient_count (p : ℤ) (i : L → P → ℤ) (τ s : L → ℤ)
    (hL : (Fintype.card L : ℤ) = p^2 + p + 1)
    (hi : ∀ l x, i l x * i l x = i l x)
    (hp : ∀ x, ∑ l, i l x = p+1)
    (hu : ∀ x y, x ≠ y → ∑ l, i l x * i l y = 1)
    (ht : ∑ l, τ l = (Fintype.card P : ℤ))
    (h : ∀ l, LineType (hits i l) (τ l) (s l)) :
    ∑ l, s l = p^2 + 1 + (p+1-(Fintype.card P : ℤ))^2 := by
  simp_rw [fun l => sheets_eq _ _ _ (h l), Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [second_moment p i hi hp hu, ← Finset.mul_sum, first_moment p i hp, ht,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hL]
  ring

/-- Resolution replaces a single rational point by two projective lines
meeting at a rational point. The smooth surface is the union of the fibers. -/
theorem pencil_trace {D : Type*} [Fintype D] (p t : ℤ)
    (s : L → ℤ) (fiber : D → ℤ)
    (hd : (Fintype.card D : ℤ) = p+1)
    (hx : ∑ l, s l = p^2 + 1 + t^2)
    (hy : ∑ d, fiber d = (∑ l, s l) - 1 + (2*(p+1)-1)) :
    ∑ d, fiber d = (p+1)^2 + t^2 ∧ ∑ d, (p+1-fiber d) = -t^2 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hd, hy, hx]
  constructor <;> ring

theorem p256_trace_value :
    t = 89188191154553853111372247798585809583 := by decide +kernel

end CompactDualSpectrum.GridComparison.P256.K3Count

#print axioms CompactDualSpectrum.GridComparison.P256.K3Count.sheets_eq
#print axioms CompactDualSpectrum.GridComparison.P256.K3Count.first_moment
#print axioms CompactDualSpectrum.GridComparison.P256.K3Count.second_moment
#print axioms CompactDualSpectrum.GridComparison.P256.K3Count.quotient_count
#print axioms CompactDualSpectrum.GridComparison.P256.K3Count.pencil_trace
#print axioms CompactDualSpectrum.GridComparison.P256.K3Count.p256_trace_value
