import PrimeFiniteDegreeFloor
import PrimePoleHeight

/-!
# Depth bounds for fixed affine formulas

The geometry enters explicitly through the pole data, the vanishing of
the residual at the sample points, and the translated morphism in the
case of an identity. No concrete curve function field is assumed by Lean.
-/

namespace CompactDualSpectrum.GridComparison.P256

variable {A K I : Type*} [AddCommGroup A] [Field K]

/-- Comparing two values cancels an arbitrary translation. -/
theorem translated_scalar_eq {x y c : A} (ho : addOrderOf (x-y) = nR)
    {s r : ℤ} (hx : s • x + c = r • x) (hy : s • y + c = r • y) :
    (s : ZMod nR) = (r : ZMod nR) := by
  have hz : (s-r) • (x-y) = 0 := by
    rw [sub_smul, smul_sub, smul_sub, ← hx, ← hy]
    abel
  have hd := addOrderOf_dvd_iff_zsmul_eq_zero.mpr hz
  rwa [ho, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero] at hd

/-- On a smooth curve, a nonzero function vanishing at every point
of S has an inverse with a pole of order at least one at each point. -/
theorem vanishing_count (H : PoleHeight K I) (S : Finset I) {f : K}
    (h : ∀ i ∈ S, 1 ≤ H.pole f⁻¹ i) : S.card ≤ H.height f := by
  calc
    _ = ∑ _i ∈ S, 1 := by simp
    _ ≤ ∑ i ∈ S, H.pole f⁻¹ i := Finset.sum_le_sum h
    _ ≤ H.height f⁻¹ := H.partial_le _ S
    _ = _ := H.height_inv f

/-- In the identity case the output is a translated geometric map.
The parameters here encode its restriction at two inputs and the
pole degree of the pulled-back ordinate. -/
def TranslatedMatch (H : PoleHeight K I) (Y : K) (x y : A) (r : ℤ) : Prop :=
  ∃ (u v : ℤ) (c : A), (u+v) • x + c = r • x ∧
    (u+v) • y + c = r • y ∧ (H.height Y : ℤ) = 3*frobeniusNorm u v

theorem translated_match_depth (H : PoleHeight K I) {Y : K} {d : ℕ}
    (hY : H.AtDepth Y d) {x y : A} (ho : addOrderOf (x-y) = nR)
    {r : ℤ} (hr : (r : ZMod nR)^2 + (r : ZMod nR) + 1 = 0)
    (hm : TranslatedMatch H Y x y r) : 258 ≤ d := by
  obtain ⟨u,v,c,hx,hy,he⟩ := hm
  have hres := translated_scalar_eq ho hx hy
  have hdeg := finite_degree_floor u v (by rw [hres]; exact hr)
  have hheight := H.formula_height hY
  by_contra! hu
  have hp : (2:ℕ)^d ≤ 2^257 := pow_le_pow_right₀ (by decide) (by omega)
  have hn : (2:ℕ)^257 < 3*nR := by decide +kernel
  omega

/-- A path matching two distinct inputs and possibly many more
either has large depth or has a bounded number of agreement points.
The two geometric hypotheses only apply in their respective cases. -/
theorem affine_agreement (H : PoleHeight K I) {X Y : K} {d : ℕ}
    (hX : H.AtDepth X d) (hY : H.AtDepth Y d) (b : K) (hb : H.height b = 0)
    {x y : A} (ho : addOrderOf (x-y) = nR)
    {r : ℤ} (hr : (r : ZMod nR)^2 + (r : ZMod nR) + 1 = 0)
    (S : Finset I)
    (hz : Y^2 - (X^3 - 3*X + b) ≠ 0 →
      ∀ i ∈ S, 1 ≤ H.pole (Y^2 - (X^3 - 3*X + b))⁻¹ i)
    (hm : Y^2 - (X^3 - 3*X + b) = 0 → TranslatedMatch H Y x y r) :
    258 ≤ d ∨ S.card ≤ 15 * 2^d := by
  by_cases he : Y^2 - (X^3 - 3*X + b) = 0
  · exact Or.inl (translated_match_depth H hY ho hr (hm he))
  · exact Or.inr ((vanishing_count H S (hz he)).trans
      (H.residual_height hX hY b hb))

/-- The total formula has n-1 affine inputs. -/
theorem affine_depth (H : PoleHeight K I) {X Y : K} {d : ℕ}
    (hX : H.AtDepth X d) (hY : H.AtDepth Y d) (b : K) (hb : H.height b = 0)
    {x y : A} (ho : addOrderOf (x-y) = nR)
    {r : ℤ} (hr : (r : ZMod nR)^2 + (r : ZMod nR) + 1 = 0)
    (S : Finset I) (hS : S.card = nR - 1)
    (hz : Y^2 - (X^3 - 3*X + b) ≠ 0 →
      ∀ i ∈ S, 1 ≤ H.pole (Y^2 - (X^3 - 3*X + b))⁻¹ i)
    (hm : Y^2 - (X^3 - 3*X + b) = 0 → TranslatedMatch H Y x y r) :
    253 ≤ d := by
  by_contra! hu
  have hp : (2:ℕ)^d ≤ 2^252 := pow_le_pow_right₀ (by decide) (by omega)
  have hn : 15 * (2:ℕ)^252 < nR - 1 := by decide +kernel
  have ha := affine_agreement H hX hY b hb ho hr S hz hm
  omega

end CompactDualSpectrum.GridComparison.P256

#print axioms CompactDualSpectrum.GridComparison.P256.translated_scalar_eq
#print axioms CompactDualSpectrum.GridComparison.P256.vanishing_count
#print axioms CompactDualSpectrum.GridComparison.P256.translated_match_depth
#print axioms CompactDualSpectrum.GridComparison.P256.affine_agreement
#print axioms CompactDualSpectrum.GridComparison.P256.affine_depth
