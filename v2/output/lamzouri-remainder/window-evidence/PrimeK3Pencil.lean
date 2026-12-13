import PrimeReciprocalCover
import Mathlib.Algebra.CubicDiscriminant

/-!
# The signed chord discriminant and the horizontal pencil

These are affine identities, with roots counted with multiplicity.
The horizontal parameter is c. The order of the three roots fixes the
sign of the sheet coordinate. The inverse chart assumes 2 and 3s nonzero.
-/

noncomputable section
namespace CompactDualSpectrum.GridComparison.P256.K3Pencil

open CompactDualSpectrum.ReciprocalCover

variable {K : Type*} [Field K]

def chord (b m c : K) : Cubic K :=
  ⟨1, -m^2, -3-2*m*c, b-c^2⟩

def delta (x y z : K) : K := (x-y)*(x-z)*(y-z)

theorem chord_eval (b m c x : K) :
    (chord b m c).toPoly.eval x = x^3 - 3*x + b - (m*x+c)^2 := by
  simp only [chord, Cubic.toPoly, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  ring

/-- Mathlib's discriminant, including the multiplicities of coincident roots. -/
theorem delta_sq {b m c x y z : K} (h : (chord b m c).roots = {x,y,z}) :
    (delta x y z)^2 = (chord b m c).discr := by
  have he := Cubic.discr_eq_prod_three_roots (P := chord b m c) (φ := RingHom.id K)
    (show (chord b m c).a ≠ 0 from one_ne_zero) (x := x) (y := y) (z := z) h
  simpa only [RingHom.id_apply, chord, one_mul, delta] using he.symm

theorem delta_cycle (x y z : K) : delta y z x = delta x y z := by
  unfold delta
  ring

theorem delta_flip (x y z : K) : delta x z y = -delta x y z := by
  unfold delta
  ring

theorem horizontal_discr (b c : K) :
    (chord b 0 c).discr = -27*((c^2-b)^2-4) := by
  unfold chord Cubic.discr
  ring

def sheet (s u : K) : K := 3*s*(u-u⁻¹)

def recover (b c s d : K) : K := (c^2-b + d/(3*s))/2

theorem companion_iff {b c u : K} (hu : u ≠ 0) :
    (c*u)^2 = companion b u ↔ c^2 = b + (u+u⁻¹) := by
  unfold companion
  constructor
  · intro h
    field_simp
    apply mul_left_cancel₀ hu
    linear_combination h
  · intro h
    rw [mul_pow, h]
    field_simp
    ring

theorem sheet_sq {b c s u : K} (hs : s^2 = -3) (hu : u ≠ 0)
    (hc : c^2 = b + (u+u⁻¹)) :
    (sheet s u)^2 = (chord b 0 c).discr := by
  rw [horizontal_discr, hc, sheet, mul_pow, mul_pow, hs]
  field_simp
  ring

theorem sheet_reciprocal (s u : K) : sheet s u⁻¹ = -sheet s u := by
  rw [sheet, sheet, inv_inv]
  ring

theorem recover_sheet {b c s u : K} (h2 : (2:K) ≠ 0) (h3s : 3*s ≠ 0)
    (hc : c^2 = b + (u+u⁻¹)) : recover b c s (sheet s u) = u := by
  rw [recover, sheet, mul_div_cancel_left₀ _ h3s, hc]
  apply (div_eq_iff h2).mpr
  ring

theorem sheet_recover {b c s d : K} (h2 : (2:K) ≠ 0) (h3s : 3*s ≠ 0)
    (hs : s^2 = -3) (hd : d^2 = (chord b 0 c).discr) :
    let u := recover b c s d
    u ≠ 0 ∧ (c*u)^2 = companion b u ∧ sheet s u = d := by
  let u := recover b c s d
  let v := (c^2-b - d/(3*s))/2
  have he : (d/(3*s))^2 = (c^2-b)^2 - 4 := by
    rw [div_pow, div_eq_iff (pow_ne_zero 2 h3s), hd, horizontal_discr, mul_pow, hs]
    ring
  have huv : u*v = 1 := by
    unfold u recover v
    rw [div_mul_div_comm, div_eq_iff (mul_ne_zero h2 h2)]
    linear_combination -he
  have hu : u ≠ 0 := left_ne_zero_of_mul_eq_one huv
  have hv : u⁻¹ = v := inv_eq_of_mul_eq_one_right huv
  refine ⟨hu, (companion_iff hu).mpr ?_, ?_⟩
  · rw [hv]
    unfold u recover v
    field_simp
    ring
  · change sheet s u = d
    rw [sheet, hv, mul_comm, ← eq_div_iff h3s]
    unfold u recover v
    field_simp
    ring

private theorem horizontal_roots {b c x y z : K}
    (hs : y+z = -x) (hp : y*z = x^2-3) (hc : c^2 = cubicTrace x + b) :
    (chord b 0 c).roots = {x,y,z} := by
  have eq : chord b 0 c =
      ⟨1, -(x+y+z), x*y+x*z+y*z, -(x*y*z)⟩ := by
    unfold cubicTrace at hc
    ext
    · rfl
    · change -(0:K)^2 = -(x+y+z)
      linear_combination hs
    · change -3-2*0*c = x*y+x*z+y*z
      linear_combination -x*hs - hp
    · change b-c^2 = -(x*y*z)
      linear_combination x*hp - hc
  rw [eq, Cubic.roots, ← Cubic.prod_X_sub_C_eq]
  rw [Polynomial.roots_mul (by
        exact mul_ne_zero (mul_ne_zero (Polynomial.X_sub_C_ne_zero x)
          (Polynomial.X_sub_C_ne_zero y)) (Polynomial.X_sub_C_ne_zero z)),
      Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero x)
        (Polynomial.X_sub_C_ne_zero y))]
  simp only [Polynomial.roots_X_sub_C, Multiset.cons_add, Multiset.singleton_add]
  rfl

theorem orientation_square {ζ : K} (hζ : ζ^2+ζ+1 = 0) : (2*ζ+1)^2 = -3 := by
  linear_combination 4 * hζ

private theorem rotated_data {ζ z : K} (hζ : ζ^2+ζ+1 = 0) (hz : z ≠ 0) :
    let x := gaussianPair z
    let y := gaussianPair (ζ*z)
    let t := gaussianPair (ζ^2*z)
    y+t = -x ∧ y*t = x^2-3 ∧ y-t = (2*ζ+1)*(z-z⁻¹) := by
  have h3 : ζ^3 = 1 := by linear_combination (ζ-1)*hζ
  have h4 : ζ^4 = ζ := by linear_combination ζ*h3
  have h1 : ζ⁻¹ = ζ^2 := inv_eq_of_mul_eq_one_right (by linear_combination h3)
  have h2 : (ζ^2)⁻¹ = ζ := inv_eq_of_mul_eq_one_right (by linear_combination h3)
  dsimp only [gaussianPair]
  rw [mul_inv, mul_inv, h1, h2]
  refine ⟨?_,?_,?_⟩
  · linear_combination (z+z⁻¹)*hζ
  · have hz' : z*z⁻¹ = 1 := mul_inv_cancel₀ hz
    linear_combination (z^2+(z⁻¹)^2)*h3 + z*z⁻¹*h4 + z*z⁻¹*hζ - 3*hz'
  · linear_combination (z⁻¹-z)*hζ

/-- From the genus-three cover to the cyclically ordered roots of the chord.
The same u = z³ simultaneously records the companion and the sign of the
discriminant, even where two roots coincide. -/
theorem cover_to_pencil {b z w ζ : K} (hz : z ≠ 0) (hc : w^2 = cover b z)
    (hζ : ζ^2+ζ+1 = 0) :
    let c := w/z^2
    let u := z^3
    let x := gaussianPair z
    let y := gaussianPair (ζ*z)
    let t := gaussianPair (ζ^2*z)
    (chord b 0 c).roots = {x,y,t} ∧
      delta x y t = sheet (2*ζ+1) u ∧
      c*u = z*w ∧ (z*w)^2 = companion b u := by
  obtain ⟨hs,hp,hd⟩ := rotated_data hζ hz
  have ho := rotated_projection hz (d := 1) (by simpa using hc : 1*w^2 = cover b z) (one_pow 3)
  rw [one_mul, one_mul] at ho
  refine ⟨horizontal_roots hs hp ho, ?_, ?_, ?_⟩
  · let x := gaussianPair z
    let y := gaussianPair (ζ*z)
    let t := gaussianPair (ζ^2*z)
    have he : (x-y)*(x-t) = 3*(x^2-1) := by
      linear_combination -x*hs + hp
    change (x-y)*(x-t)*(y-t) = sheet (2*ζ+1) (z^3)
    rw [he, hd]
    unfold x gaussianPair sheet
    field_simp
    ring
  · field_simp
  · simpa only [one_mul] using
      companion_projection (by simpa using hc : 1*w^2 = cover b z)

end CompactDualSpectrum.GridComparison.P256.K3Pencil

#print axioms CompactDualSpectrum.GridComparison.P256.K3Pencil.chord_eval
#print axioms CompactDualSpectrum.GridComparison.P256.K3Pencil.delta_sq
#print axioms CompactDualSpectrum.GridComparison.P256.K3Pencil.delta_cycle
#print axioms CompactDualSpectrum.GridComparison.P256.K3Pencil.delta_flip
#print axioms CompactDualSpectrum.GridComparison.P256.K3Pencil.horizontal_discr
#print axioms CompactDualSpectrum.GridComparison.P256.K3Pencil.companion_iff
#print axioms CompactDualSpectrum.GridComparison.P256.K3Pencil.sheet_sq
#print axioms CompactDualSpectrum.GridComparison.P256.K3Pencil.sheet_reciprocal
#print axioms CompactDualSpectrum.GridComparison.P256.K3Pencil.recover_sheet
#print axioms CompactDualSpectrum.GridComparison.P256.K3Pencil.sheet_recover
#print axioms CompactDualSpectrum.GridComparison.P256.K3Pencil.orientation_square
#print axioms CompactDualSpectrum.GridComparison.P256.K3Pencil.cover_to_pencil
