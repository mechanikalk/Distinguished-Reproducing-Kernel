import PrimeSeventyBall
import PrimeTightObstruction

/-!
# Doubling on the directions through the chart origin

For nonzero points the direction of the placement is [x : 1].
It forgets the sign of the ordinate. Identifying the two signs cannot
erase a prime cycle of odd length 71. A projective update of these
directions would force at least 70 coordinates over the field of the
representatives, although the directions use just two.
-/

noncomputable section
namespace CompactDualSpectrum.Seventy

open CompactDualSpectrum.GridComparison
open CompactDualSpectrum.Transport (basePoint base_order scalar_return_iff finite_curve)
open CompactDualSpectrum.Tight (nativeField)

local instance : Fact pR.Prime := ⟨p256_field_prime⟩
local instance : Finite P256.E.Point := finite_curve

/-- A representative of the direction for every nonidentity point. -/
def direction (P : P256.E.Point) : Fin 2 → ℂ := ![(abscissa P : ℂ), 1]

/-- Multiplication by the signed ordinate clears the common chart denominator. -/
theorem placement_direction (P : P256.E.Point) (hp : P ≠ 0) :
    (ordinate P : ℂ) • ![(placement P).1, (placement P).2] = direction P := by
  have h : (ordinate P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ordinate_ne hp)
  funext j
  fin_cases j <;> simp [placement, direction, mul_div_cancel₀ _ h, mul_inv_cancel₀ h]

/-- Away from infinity equality of abscissae identifies exactly the two signs. -/
theorem abscissa_iff_sign {P Q : P256.E.Point} (hp : P ≠ 0) (hq : Q ≠ 0) :
    abscissa P = abscissa Q ↔ P = Q ∨ P = -Q := by
  constructor
  · intro h
    have hs : ordinate P ^ 2 = ordinate Q ^ 2 := by
      rw [ordinate_sq P hp, ordinate_sq Q hq, h]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with hy | hy
    · left
      exact placement_injective (by rw [placement, placement, h, hy])
    · right
      exact placement_injective (by rw [placement, placement, abscissa_neg, ordinate_neg, h, hy])
  · rintro (rfl | rfl)
    · rfl
    · exact abscissa_neg _

private abbrev NonzeroPoint := {P : P256.E.Point // P ≠ 0}

private def shift (P : NonzeroPoint) : NonzeroPoint :=
  ⟨(2:ℕ) • P.val, fun h => P.property (Transport.no_two_torsion _ h)⟩

private def start : NonzeroPoint :=
  ⟨basePoint, WeierstrassCurve.Affine.Point.some_ne_zero Transport.basePoint_nonsingular⟩

private theorem shift_val (j : ℕ) (P : NonzeroPoint) :
    (shift^[j] P).val = (fun Q : P256.E.Point => (2:ℕ) • Q)^[j] P.val := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    rfl

private theorem shift_period (j : ℕ) : shift^[j] start = start ↔ (nR-1)/2 ∣ j := by
  rw [← Subtype.val_inj, shift_val]
  change (fun Q : P256.E.Point => (2:ℕ) • Q)^[j] basePoint = basePoint ↔ _
  rw [scalar_return_iff basePoint base_order, Nat.cast_ofNat,
    ← orderOf_dvd_iff_pow_eq_one, Plane.double_period]

/-- Equality of directions implies a return after at most two such strides. -/
private theorem sign_return (k : ℕ)
    (h : abscissa (shift^[k] start).val = abscissa start.val) :
    shift^[k+k] start = start := by
  rcases (abscissa_iff_sign (shift^[k] start).property start.property).mp h with he | he
  · have hret := Subtype.ext he
    rw [Function.iterate_add_apply, hret, hret]
  · apply Subtype.ext
    rw [Function.iterate_add_apply, shift_val, he, Transport.iterate_scalar]
    change nsmulAddMonoidHom (2^k) (-start.val) = _
    rw [map_neg]
    change -((2^k:ℕ) • start.val) = _
    rw [shift_val, Transport.iterate_scalar] at he
    rw [he, neg_neg]

private theorem direction_field_irreducible :
    Irreducible (Polynomial.cyclotomic 71 ↥nativeField) := by
  have hq : Nat.Prime 71 := by decide +kernel
  have hc : Nat.Coprime (4 * (pR * nR)) 71 :=
    (hq.coprime_iff_not_dvd.mpr (by decide +kernel)).symm
  have hm : 0 < 4 * (pR * nR) := by decide +kernel
  exact Three.coprime_irreducible hm hq.pos hc (Complex.isPrimitiveRoot_exp _ hm.ne')

set_option maxRecDepth 4096 in
/-- Even a singular complex matrix with a separate nonzero scale at each input
cannot implement doubling on these projective directions. -/
theorem no_direction_double (T : Module.End ℂ (Fin 2 → ℂ)) :
    ¬ ∀ P : P256.E.Point, P ≠ 0 → ∃ s : ℂ, s ≠ 0 ∧
      T (direction P) = s • direction ((2 : ℕ) • P) := by
  intro step
  let w : NonzeroPoint → Fin 2 → nativeField := fun P => ![abscissa P.val, 1]
  have hw (P : NonzeroPoint) : Three.embed nativeField (w P) = direction P.val := by
    funext j
    fin_cases j <;> simp [Three.embed, w, direction]
  have rel (P : NonzeroPoint) : ∃ s : ℂ, s ≠ 0 ∧
      T (Three.embed nativeField (w P)) = s • Three.embed nativeField (w (shift P)) := by
    rw [hw, hw]
    exact step P.val P.property
  obtain ⟨B, hb⟩ := Three.descend nativeField w shift T rel
  have hq : Nat.Prime 71 := by decide +kernel
  obtain ⟨k, hk⟩ := (show 71 ∣ (nR-1)/2 by decide +kernel)
  have hkpos : 0 < k := Nat.pos_of_mul_pos_left (show 0 < 71*k by rw [← hk]; decide)
  have hlt : k+k < (nR-1)/2 := by
    rw [hk]
    omega
  have hret := (shift_period (k*71)).mpr (by rw [hk, Nat.mul_comm k 71])
  obtain ⟨c, hc, hr⟩ := Three.scale_iterate w shift B hb (k*71) start
  rw [hret, pow_mul] at hr
  have hmove (a : nativeField) : (B^k) (w start) ≠ a • w start := by
    intro he
    obtain ⟨s, hs, ht⟩ := Three.scale_iterate w shift B hb k start
    have hh := ht.symm.trans he
    have ha : s = a := by
      have hv : s * 1 = a * 1 := congrFun hh 1
      simpa using hv
    subst a
    have hv : s * (abscissa (shift^[k] start).val : nativeField) =
        s * (abscissa start.val : nativeField) := congrFun hh 0
    have hx := Nat.cast_inj.mp (mul_left_cancel₀ hs hv)
    exact hlt.not_ge (Nat.le_of_dvd (by omega) ((shift_period _).mp (sign_return k hx)))
  have hdim := Tight.prime_projective_min hq direction_field_irreducible (B^k) (w start) c hc hr hmove
  rw [Module.finrank_pi, Fintype.card_fin] at hdim
  exact (by decide : ¬ 71-1 ≤ (2:ℕ)) hdim

#print axioms placement_direction
#print axioms abscissa_iff_sign
#print axioms no_direction_double

end CompactDualSpectrum.Seventy
