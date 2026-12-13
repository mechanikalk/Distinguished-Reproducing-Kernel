import PrimePlaneConic
import PrimePlaneKernel

/-!
# A computable signed compact-kernel chart

The public input is either infinity or a pair of canonical residue
representatives. All executable outputs are rational. The map into ℂ
and the comparison with the curve law are separate specifications.
-/

namespace CompactDualSpectrum.Direct

open CompactDualSpectrum.GridComparison
open CompactDualSpectrum.Plane
open WeierstrassCurve.Affine

local instance : Fact pR.Prime := ⟨p256_field_prime⟩

/-- The input uses ordinary least nonnegative representatives. -/
abbrev Input := Option (ℕ × ℕ)

/-- Common denominator of the reciprocal cubic compact response at (1,1). -/
def denom (j x : ℕ) : ℕ := (1 + (x + x^j))^3

def amplitude (j x : ℕ) : ℚ := (denom j x : ℚ)⁻¹

/-- The sign distinguishes a finite point from its opposite. -/
def signed (j : ℕ) : Input → ℚ
  | none => 0
  | some (x,y) => if y < pR-y then amplitude j x else -amplitude j x

/-- An executable homogeneous triple. The second and third entries are
the first and second powers of the signed response. -/
def encode (j : ℕ) (p : Input) : ℚ × ℚ × ℚ :=
  let t := signed j p
  (1, t, t^2)

def raw : P256.E.Point → Input
  | .zero => none
  | .some x y _ => some (x.val,y.val)

theorem denom_strict (j : ℕ) : StrictMono (denom j) := by
  intro a b h
  exact Nat.pow_lt_pow_left
    (Nat.add_lt_add_left (Nat.add_lt_add_of_lt_of_le h (Nat.pow_le_pow_left h.le j)) _)
    (by decide)

theorem amplitude_pos (j x : ℕ) : 0 < amplitude j x := by
  unfold amplitude denom
  positivity

theorem amplitude_injective (j : ℕ) : Function.Injective (amplitude j) := by
  intro x y h
  rw [amplitude, amplitude, inv_inj] at h
  exact (denom_strict j).injective (Nat.cast_injective h)

/-- The executable rational arithmetic evaluates exactly the prior compact
kernel at the lifted point (x,x^j) and probe (1,1). -/
theorem kernel_formula (j x : ℕ) :
    (amplitude j x : ℂ) =
      PrimeChart.normalizedCompactKernel ((x : ℂ), (x : ℂ)^j) (1,1) := by
  simp [amplitude, denom, PrimeChart.normalizedCompactKernel]

theorem second_mode (x : ℕ) : (amplitude 2 x : ℂ) = quadraticResponse x :=
  kernel_formula 2 x

private theorem neg_y (x y : P256.F) : P256.E.negY x y = -y := by
  simp [negY, P256.E, minusThreeCurve]

private theorem distinct_y {x y : P256.F} (h : P256.E.Nonsingular x y) : y ≠ -y := by
  intro hy
  apply Point.some_ne_zero h
  apply Transport.no_two_torsion
  rw [two_nsmul, add_eq_zero_iff_eq_neg, Point.neg_some, Point.some.injEq]
  exact ⟨rfl, (neg_y x y).symm ▸ hy⟩

private theorem signed_point (j : ℕ) {x y : P256.F} (h : P256.E.Nonsingular x y) :
    signed j (raw (.some x y h)) =
      if y.val < (-y).val then amplitude j x.val else -amplitude j x.val := by
  haveI : NeZero y := ⟨fun he => distinct_y h (by rw [he, neg_zero])⟩
  rw [ZMod.val_neg_of_ne_zero]
  rfl

theorem signed_neg (j : ℕ) (P : P256.E.Point) :
    signed j (raw (-P)) = -signed j (raw P) := by
  rcases P with _ | ⟨x,y,h⟩
  · change (0 : ℚ) = -0
    rw [neg_zero]
  · have hy : y.val ≠ (-y).val := fun he => distinct_y h (ZMod.val_injective pR he)
    rw [Point.neg_some, signed_point, signed_point, neg_y, neg_neg]
    rcases lt_or_gt_of_ne hy with hlt | hgt
    · rw [if_neg (not_lt.mpr hlt.le), if_pos hlt]
    · rw [if_pos hgt, if_neg (not_lt.mpr hgt.le), neg_neg]

private theorem signed_ne_zero (j : ℕ) {x y : P256.F} (h : P256.E.Nonsingular x y) :
    signed j (raw (.some x y h)) ≠ 0 := by
  rw [signed_point]
  split <;> simp [(amplitude_pos j x.val).ne']

theorem signed_injective (j : ℕ) :
    Function.Injective (fun P : P256.E.Point => signed j (raw P)) := by
  rintro (_ | ⟨x,y,h⟩) (_ | ⟨u,v,h'⟩) he
  · rfl
  · exact (signed_ne_zero j h' he.symm).elim
  · exact (signed_ne_zero j h he).elim
  change signed j (raw (.some x y h)) = signed j (raw (.some u v h')) at he
  have hx : x = u := by
    have hs := congrArg abs he
    rw [signed_point, signed_point] at hs
    apply ZMod.val_injective pR
    apply amplitude_injective j
    split_ifs at hs <;> simpa only [abs_neg, abs_of_pos (amplitude_pos _ _)] using hs
  rw [Point.some.injEq]
  refine ⟨hx,?_⟩
  rcases Y_eq_of_X_eq h.1 h'.1 hx with hxy | hxy
  · exact hxy
  · have hd : Point.some x y h = -(Point.some u v h') := by
      rw [Point.neg_some, Point.some.injEq]
      exact ⟨hx,hxy⟩
    rw [hd, signed_neg] at he
    exact (signed_ne_zero j h' (by linarith)).elim

noncomputable def tag (j : ℕ) (P : P256.E.Point) : ℂ := signed j (raw P)
noncomputable def chart (j : ℕ) (P : P256.E.Point) : CP2 := conicPoint (tag j P)

theorem exact_coordinates (j : ℕ) (P : P256.E.Point) :
    let c := encode j (raw P)
    ((c.1 : ℂ), (c.2.1 : ℂ), (c.2.2 : ℂ)) =
      (conicVec (tag j P) 0, conicVec (tag j P) 1, conicVec (tag j P) 2) := by
  change ((↑(1 : ℚ) : ℂ), tag j P, ((signed j (raw P) ^ 2 : ℚ) : ℂ)) =
    (tag j P ^ 0, tag j P ^ 1, tag j P ^ 2)
  simp [tag]

theorem tag_injective (j : ℕ) : Function.Injective (tag j) :=
  Rat.cast_injective.comp (signed_injective j)

theorem chart_injective (j : ℕ) : Function.Injective (chart j) :=
  conic_injective.comp (tag_injective j)

theorem chart_neg (j : ℕ) (P : P256.E.Point) :
    Projectivization.map (conicDiag (-1)) (conicDiag_bijective (by simp)).1
      (chart j P) = chart j (-P) := by
  rw [chart, chart, conic_translate (by simp : (-1 : ℂ) ≠ 0)]
  simp [tag, signed_neg]

#print axioms kernel_formula
#print axioms second_mode
#print axioms signed_injective
#print axioms exact_coordinates
#print axioms chart_injective
#print axioms chart_neg

end CompactDualSpectrum.Direct
