import PrimeSeventyTangent
import PrimeSeventyCubic
import Mathlib.LinearAlgebra.Projectivization.Basic

/-!
# The whole lifted complex cubic in the projective plane

The origin of the elliptic group has representative [0 : 1 : 0].
All other points have representatives [X : Y : 1]. The range theorem
applies to any nonzero homogeneous representative, independently of
scale. This is the complex curve defined by the lifted coefficient.
-/

noncomputable section
namespace CompactDualSpectrum.Seventy

open CompactDualSpectrum.GridComparison

def wholeRep : complexCurve.Point → Fin 3 → ℂ
  | .zero => ![0, 1, 0]
  | .some X Y _ => ![X, Y, 1]

theorem wholeRep_ne (P : complexCurve.Point) : wholeRep P ≠ 0 := by
  intro he
  cases P with
  | zero => exact one_ne_zero (congrFun he 1 : (1 : ℂ) = 0)
  | some X Y h => exact one_ne_zero (congrFun he 2 : (1 : ℂ) = 0)

/-- Homogeneous embedding of all points of the lifted complex curve. -/
def whole (P : complexCurve.Point) : Projectivization ℂ (Fin 3 → ℂ) :=
  Projectivization.mk ℂ (wholeRep P) (wholeRep_ne P)

@[simp] theorem whole_zero : whole 0 =
    Projectivization.mk ℂ ![0, 1, 0] (wholeRep_ne 0) := rfl

@[simp] theorem whole_some (X Y : ℂ) (h : complexCurve.Nonsingular X Y) :
    whole (.some X Y h) = Projectivization.mk ℂ ![X, Y, 1] (wholeRep_ne (.some X Y h)) := rfl

theorem whole_injective : Function.Injective whole := by
  intro P Q he
  rw [whole, whole, Projectivization.mk_eq_mk_iff'] at he
  obtain ⟨a, ha⟩ := he
  have hne : a ≠ 0 := by
    intro hz
    rw [hz, zero_smul] at ha
    exact wholeRep_ne P ha.symm
  have hZ := congrFun ha 2
  rcases P with _ | ⟨X, Y, h⟩ <;> rcases Q with _ | ⟨U, V, g⟩
  · rfl
  · change a * 1 = 0 at hZ
    exact (hne (by simpa using hZ)).elim
  · change a * 0 = 1 at hZ
    exact (zero_ne_one (by simpa only [mul_zero] using hZ : (0 : ℂ) = 1)).elim
  · change a * 1 = 1 at hZ
    rw [mul_one] at hZ
    rw [hZ, one_smul] at ha
    have hx : U = X := congrFun ha 0
    have hy : V = Y := congrFun ha 1
    subst U V
    rfl

theorem complex_discriminant : complexCurve.Δ ≠ 0 := by
  rw [minusThree_discriminant]
  have hb : (bR : ℂ)^2 ≠ 4 := by exact_mod_cast (by decide +kernel : bR^2 ≠ 4)
  exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr hb.symm)

theorem cubic_affine_iff (X Y : ℂ) : cubic X Y 1 = 0 ↔ complexCurve.Nonsingular X Y := by
  rw [← WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero complex_discriminant,
    WeierstrassCurve.Affine.equation_iff']
  simp only [complexCurve, minusThreeCurve, cubic, zero_mul, add_zero, mul_one, one_pow]
  constructor <;> intro h <;> linear_combination h

theorem wholeRep_cubic (P : complexCurve.Point) :
    cubic (wholeRep P 0) (wholeRep P 1) (wholeRep P 2) = 0 := by
  cases P with
  | zero => exact (cubic_infinity_iff 0 1).mpr rfl
  | some X Y h => exact (cubic_affine_iff X Y).mpr h

/-- Vanishing on any given nonzero representative is necessary and sufficient. -/
theorem whole_range_iff (P : Fin 3 → ℂ) (hp : P ≠ 0) :
    Projectivization.mk ℂ P hp ∈ Set.range whole ↔ cubic (P 0) (P 1) (P 2) = 0 := by
  constructor
  · rintro ⟨Q, he⟩
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ P (wholeRep Q) hp
      (wholeRep_ne Q)).mp he.symm
    rw [← ha, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, cubic_scale, wholeRep_cubic, mul_zero]
  · intro he
    by_cases hz : P 2 = 0
    · rw [hz, cubic_infinity_iff] at he
      refine ⟨0, ?_⟩
      rw [eq_comm, whole_zero, Projectivization.mk_eq_mk_iff']
      refine ⟨P 1, ?_⟩
      funext j
      fin_cases j <;> simp [he, hz]
    · have h := cubic_scale (P 2)⁻¹ (P 0) (P 1) (P 2)
      rw [inv_mul_cancel₀ hz, he, mul_zero] at h
      refine ⟨.some _ _ ((cubic_affine_iff _ _).mp h), ?_⟩
      rw [whole_some, Projectivization.mk_eq_mk_iff']
      refine ⟨(P 2)⁻¹, ?_⟩
      funext j
      fin_cases j <;> simp [hz]

/-- An equivalent range statement using a chosen representative of each class. -/
theorem whole_range :
    Set.range whole = {p | cubic (p.rep 0) (p.rep 1) (p.rep 2) = 0} := by
  ext p
  simpa using whole_range_iff p.rep p.rep_nonzero

private theorem middle_ne (u v : ℂ) : ![u, (1 : ℂ), v] ≠ 0 := by
  intro h
  exact one_ne_zero (congrFun h 1 : (1 : ℂ) = 0)

/-- The Y ≠ 0 chart. Its coordinates are X/Y and Z/Y. -/
def middleChart (u v : ℂ) : Projectivization ℂ (Fin 3 → ℂ) :=
  Projectivization.mk ℂ ![u, 1, v] (middle_ne u v)

theorem whole_zero_in_middle : whole 0 = middleChart 0 0 := rfl

/-- The Y ≠ 0 chart contains infinity and misses a finite point of the curve. -/
theorem whole_misses_middle :
    ∃ p ∈ Set.range whole, ∀ u v : ℂ, p ≠ middleChart u v := by
  obtain ⟨X, hx⟩ := cubic_misses_chart
  let Q : complexCurve.Point := .some X 0 ((cubic_affine_iff X 0).mp hx)
  refine ⟨whole Q, ⟨Q, rfl⟩, ?_⟩
  intro u v he
  rw [eq_comm, whole, middleChart, Projectivization.mk_eq_mk_iff'] at he
  obtain ⟨a, ha⟩ := he
  have hy : a * 0 = (1 : ℂ) := congrFun ha 1
  rw [mul_zero] at hy
  exact zero_ne_one hy

#print axioms whole_zero
#print axioms whole_some
#print axioms whole_injective
#print axioms cubic_affine_iff
#print axioms whole_range_iff
#print axioms whole_range
#print axioms whole_zero_in_middle
#print axioms whole_misses_middle

end CompactDualSpectrum.Seventy
