import PrimeSeventyFinite
import PrimeSeventyWhole
import PrimeSeventyLift

/-!
# Comparing three different constructions

The true projective completion is over the residue field. The selected
complex cubic has its own group law. All the selected representatives
lie inside the negative-line ball, while the full complex cubic also
has points outside this chart. Its two-torsion obstructs linearizing
complex doubling by a projective automorphism.
-/

noncomputable section
namespace CompactDualSpectrum.Seventy

open CompactDualSpectrum.GridComparison
open WeierstrassCurve.Affine

local instance : Fact pR.Prime := ⟨p256_field_prime⟩

theorem compact_eq_whole (P : P256.E.Point) :
    compactPoint P = whole (lift P) := by
  by_cases hp : P = 0
  · rw [hp,lift_zero,compact_identity,whole_zero]
  rw [lift_some _ hp, whole_some, compactPoint, Projectivization.mk_eq_mk_iff']
  have hn := Complex.ofReal_ne_zero.mpr (ordinate_ne hp)
  refine ⟨(ordinate P : ℂ)⁻¹,?_⟩
  funext j
  fin_cases j <;> simp [placement, hn, div_eq_mul_inv, mul_comm]

theorem ball_eq_compact (P : P256.E.Point) :
    middleChart (ballPoint P).val.1 (ballPoint P).val.2 = compactPoint P := rfl

theorem finite_image_proper : Set.range compactPoint ⊂ Set.range whole := by
  constructor
  · rintro _ ⟨P,rfl⟩
    exact ⟨lift P, (compact_eq_whole P).symm⟩
  · intro h
    obtain ⟨x,hx,hm⟩ := whole_misses_middle
    obtain ⟨P,rfl⟩ := h hx
    exact hm _ _ (ball_eq_compact P).symm

theorem mismatch_in_plane :
    compactPoint ((2 : ℕ) • Three.atZero) ≠ whole ((2 : ℕ) • lift Three.atZero) := by
  rw [compact_eq_whole]
  exact fun he => lift_fails_double (whole_injective he)

/-- The missing Y=0 point is nontrivial two-torsion on the complex cubic. -/
theorem complex_two_torsion : ∃ P : complexCurve.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0 := by
  obtain ⟨x,hx⟩ := cubic_misses_chart
  have h := (cubic_affine_iff x 0).mp hx
  refine ⟨.some x 0 h,Point.some_ne_zero h,?_⟩
  rw [two_nsmul, add_eq_zero_iff_eq_neg, Point.neg_some, Point.some.injEq]
  simp [negY,complexCurve,minusThreeCurve]

theorem no_whole_projectivity (T : Module.End ℂ (Fin 3 → ℂ)) (ht : Function.Injective T) :
    ¬ ∀ P, Projectivization.map T ht (whole P) = whole ((2 : ℕ) • P) := by
  intro step
  obtain ⟨P,hp,h2⟩ := complex_two_torsion
  apply hp
  apply whole_injective
  apply Projectivization.map_injective (τ := RingHom.id ℂ) T ht
  rw [step,step,h2,nsmul_zero]

#print axioms compact_eq_whole
#print axioms ball_eq_compact
#print axioms finite_image_proper
#print axioms mismatch_in_plane
#print axioms complex_two_torsion
#print axioms no_whole_projectivity

end CompactDualSpectrum.Seventy

