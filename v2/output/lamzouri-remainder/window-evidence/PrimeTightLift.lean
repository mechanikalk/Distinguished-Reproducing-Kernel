import PrimeThreeBounds
import Mathlib.LinearAlgebra.Projectivization.Basic

/-!
# Four affine coordinates in the five-coordinate projective model

Prepending one fixes a unique representative in the first affine chart.
The block matrix diag(1,T) transports any linear action on the last four
coordinates and fixes the image of the origin.
-/

noncomputable section
namespace CompactDualSpectrum.Tight

open CompactDualSpectrum.Direct (H)

/-- The canonical homogeneous representative in the first affine chart. -/
def hom (x : Fin 4 → ℂ) : Fin 5 → ℂ := ![1, x 0, x 1, x 2, x 3]

private theorem hom_cons (x : Fin 4 → ℂ) :
    hom x = Fin.cons (α := fun _ : Fin 5 => ℂ) 1 x := by
  funext i
  fin_cases i <;> rfl

theorem hom_zero : hom 0 = ![1, 0, 0, 0, 0] := rfl

theorem hom_mem (x : Fin 4 → ℂ) (hx : ∀ j, x j ∈ H) (i : Fin 5) : hom x i ∈ H := by
  rw [hom_cons]
  cases i using Fin.cases with
  | zero => rw [Fin.cons_zero]; exact H.one_mem
  | succ i => rw [Fin.cons_succ]; exact hx i

theorem hom_ne_zero (x : Fin 4 → ℂ) : hom x ≠ 0 := by
  intro h
  exact one_ne_zero (show (1 : ℂ) = 0 from congrFun h 0)

theorem hom_injective : Function.Injective hom := by
  intro x y h
  rw [hom_cons, hom_cons] at h
  exact (Fin.cons_inj.mp h).2

theorem hom_sep {x y : Fin 4 → ℂ} {s : ℂ} (he : hom x = s • hom y) : x = y := by
  have h : (1 : ℂ) = s * 1 := congrFun he 0
  rw [mul_one] at h
  rw [← h, one_smul] at he
  exact hom_injective he

variable (T : Module.End ℂ (Fin 4 → ℂ))

/-- A block diagonal map fixing the leading coordinate. -/
def block : Module.End ℂ (Fin 5 → ℂ) where
  toFun X := Fin.cons (α := fun _ : Fin 5 => ℂ) (X 0) (T (Fin.tail X))
  map_add' X Y := by
    funext i
    cases i using Fin.cases with
    | zero => simp
    | succ i =>
      have h : Fin.tail (X + Y) = Fin.tail X + Fin.tail Y := rfl
      simp [h]
  map_smul' c X := by
    funext i
    cases i using Fin.cases with
    | zero => simp
    | succ i =>
      have h : Fin.tail (c • X) = c • Fin.tail X := rfl
      simp [h]

theorem block_apply (x : Fin 4 → ℂ) : block T (hom x) = hom (T x) := by
  simp [hom_cons, block]

theorem block_origin : block T (hom 0) = hom 0 := by rw [block_apply, map_zero]

theorem block_bijective (hT : Function.Bijective T) : Function.Bijective (block T) := by
  constructor
  · intro X Y h
    change Fin.cons (α := fun _ : Fin 5 => ℂ) (X 0) (T (Fin.tail X)) =
      Fin.cons (α := fun _ : Fin 5 => ℂ) (Y 0) (T (Fin.tail Y)) at h
    obtain ⟨h0, ht⟩ := Fin.cons_inj.mp h
    calc
      X = Fin.cons (α := fun _ : Fin 5 => ℂ) (X 0) (Fin.tail X) := (Fin.cons_self_tail _).symm
      _ = Y := by rw [h0, hT.injective ht, Fin.cons_self_tail]
  · intro Y
    obtain ⟨x, hx⟩ := hT.surjective (Fin.tail Y)
    exact ⟨Fin.cons (α := fun _ : Fin 5 => ℂ) (Y 0) x, by simp [block, hx]⟩

/-- The associated point of complex projective four-space. -/
def point (x : Fin 4 → ℂ) : Projectivization ℂ (Fin 5 → ℂ) :=
  Projectivization.mk ℂ (hom x) (hom_ne_zero x)

theorem point_injective : Function.Injective point := by
  intro x y h
  obtain ⟨_, he⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp h
  exact hom_sep he.symm

theorem point_map (hT : Function.Bijective T) (x : Fin 4 → ℂ) :
    Projectivization.map (block T) (block_bijective T hT).injective (point x) = point (T x) := by
  rw [point, point, Projectivization.map_mk, Projectivization.mk_eq_mk_iff']
  exact ⟨1, by rw [one_smul, block_apply]⟩

variable {A : Type*} (v : A → Fin 4 → ℂ)

theorem point_comp_injective (hv : Function.Injective v) : Function.Injective (point ∘ v) :=
  point_injective.comp hv

theorem point_transport (hT : Function.Bijective T) (f : A → A)
    (step : ∀ a, T (v a) = v (f a)) (a : A) :
    Projectivization.map (block T) (block_bijective T hT).injective (point (v a)) =
      point (v (f a)) := by
  rw [point_map T hT, step]

#print axioms hom_zero
#print axioms hom_mem
#print axioms hom_ne_zero
#print axioms hom_injective
#print axioms hom_sep
#print axioms block_apply
#print axioms block_origin
#print axioms block_bijective
#print axioms point_injective
#print axioms point_map
#print axioms point_comp_injective
#print axioms point_transport

end CompactDualSpectrum.Tight
