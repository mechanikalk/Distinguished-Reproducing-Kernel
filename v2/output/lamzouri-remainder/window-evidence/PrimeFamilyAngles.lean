import PrimeHesseCycle
import Mathlib.Data.Fintype.Prod

/-!
# Angular classes modulo 27

Pairs represent a + bδ with δ² = −3. Multiplication by the reduction
of π / π̄ cycles the three elements of each of eighteen disjoint classes
among the norm-one pairs. All finite checks use kernel reduction.
-/

namespace CompactDualSpectrum.GridComparison.P256.Hesse.Family

abbrev R27 := ZMod 27 × ZMod 27

def mul27 (x y : R27) : R27 :=
  (x.1*y.1 - 3*x.2*y.2, x.1*y.2 + x.2*y.1)

def norm27 (x : R27) : ZMod 27 := x.1^2 + 3*x.2^2

def pow27 (x : R27) : ℕ → R27
  | 0 => (1,0)
  | n+1 => mul27 (pow27 x n) x

def pi27 : R27 := (26,19)
def lambda27 : R27 := (13,4)
def g27 : R27 := (5,1)

def angle27 (i : Fin 18) (j : Fin 3) : R27 :=
  mul27 (pow27 g27 i.val) (pow27 lambda27 j.val)

theorem parameters27 :
    (t : ZMod 27) = 25 ∧ (pR : ZMod 27) = 4 ∧
    ((absDisc / 3 : ℤ) : ZMod 27) = 13 ∧
    (∀ s : ZMod 27, (s.val % 3 = 1 ∧ s^2 = 13) ↔ s = 16) ∧
    2*pi27.1 = (t : ZMod 27) ∧ 2*pi27.2 = -16 ∧
    norm27 pi27 = (pR : ZMod 27) ∧
    mul27 lambda27 (pi27.1,-pi27.2) = pi27 := by decide +kernel

theorem orders27 :
    pow27 g27 18 = (1,0) ∧
    (∀ i : Fin 18, pow27 g27 i.val = (1,0) → i = 0) ∧
    pow27 lambda27 3 = (1,0) ∧
    (∀ j : Fin 3, pow27 lambda27 j.val = (1,0) → j = 0) := by decide +kernel

theorem norm_angle27 : ∀ (i : Fin 18) (j : Fin 3), norm27 (angle27 i j) = 1 :=
  by decide +kernel

theorem cycle_angle27 : ∀ (i : Fin 18) (j : Fin 3),
    mul27 lambda27 (angle27 i j) = angle27 i (j+1) := by decide +kernel

set_option maxHeartbeats 1600000 in
theorem unique_angle27 : ∀ (i : Fin 18) (j : Fin 3) (k : Fin 18) (l : Fin 3),
    angle27 i j = angle27 k l → i = k ∧ j = l := by decide +kernel

set_option maxHeartbeats 1600000 in
theorem cover_angle27 : ∀ a b : ZMod 27, norm27 (a,b) = 1 →
    ∃ (i : Fin 18) (j : Fin 3), angle27 i j = (a,b) := by decide +kernel

/-- Each power of g labels one orbit of the λ-action. -/
theorem orbit_label27 (x : R27) (hx : norm27 x = 1) :
    ∃! i : Fin 18, ∃ j : Fin 3, angle27 i j = x := by
  obtain ⟨i, j, hij⟩ := cover_angle27 x.1 x.2 hx
  refine ⟨i, ⟨j, hij⟩, ?_⟩
  rintro k ⟨l, hkl⟩
  exact (unique_angle27 k l i j (hkl.trans hij.symm)).1

/-- The two coordinates are the orbit label and the position in the orbit. -/
noncomputable def angleEquiv27 :
    (Fin 18 × Fin 3) ≃ {x : R27 // norm27 x = 1} :=
  Equiv.ofBijective (fun ij => ⟨angle27 ij.1 ij.2, norm_angle27 _ _⟩) (by
    constructor
    · rintro ⟨i, j⟩ ⟨k, l⟩ h
      obtain ⟨rfl, rfl⟩ := unique_angle27 i j k l (congrArg Subtype.val h)
      rfl
    · rintro ⟨⟨a, b⟩, h⟩
      obtain ⟨i, j, hij⟩ := cover_angle27 a b h
      exact ⟨(i,j), Subtype.ext hij⟩)

theorem count_angle27 : Fintype.card {x : R27 // norm27 x = 1} = 54 := by
  rw [← Fintype.card_congr angleEquiv27, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

#print axioms parameters27
#print axioms orders27
#print axioms norm_angle27
#print axioms cycle_angle27
#print axioms unique_angle27
#print axioms cover_angle27
#print axioms orbit_label27
#print axioms angleEquiv27
#print axioms count_angle27

end CompactDualSpectrum.GridComparison.P256.Hesse.Family
