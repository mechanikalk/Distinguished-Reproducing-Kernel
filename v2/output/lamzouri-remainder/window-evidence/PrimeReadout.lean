import PrimeSeventy
import PrimeReadoutFormula
import PrimeReadoutPrecision
import PrimeReadoutSymmetry

/-!
# Unique labels, arithmetic formula size, and absolute-error limits

The scalar parametrization is injective. The quantitative statements
below apply to particular models of observation or evaluation.
They are not lower bounds for arbitrary algorithms.
-/

noncomputable section
namespace CompactDualSpectrum.Readout

open CompactDualSpectrum.GridComparison
local instance : Fact pR.Prime := ⟨p256_field_prime⟩
local instance : NeZero nR := ⟨by decide +kernel⟩

abbrev Output := Fin 70 → ℂ

def halfTurn (v : Output) : Output := fun j => v (j + 35)

theorem tuple_neg (k : ZMod nR) : tuple (-k) = halfTurn (tuple k) := by
  unfold tuple
  rw [map_neg]
  exact funext (Seventy.vector_neg (forward k))

theorem tuple_injective : Function.Injective tuple := by
  intro k r h
  exact forward.injective (Seventy.vector_separates _ _ 1 one_ne_zero
    (by rw [one_smul]; exact h))

/-- A relabeling is possible if we retain only injectivity, the image,
the identity, the generator and the half-turn. The relabeling need not
respect the group law, which is extra structure. -/
theorem ambiguity :
    ∃ G : ZMod nR → Output, Function.Injective G ∧ Set.range G = Set.range tuple ∧
      (∀ k, G (-k) = halfTurn (G k)) ∧ G 0 = tuple 0 ∧ G 1 = tuple 1 ∧ G ≠ tuple := by
  have hd : Disjoint ({1} : Set (ZMod nR)) ({2,-2,3,-3} : Set (ZMod nR)) := by
    rw [Set.disjoint_singleton_left]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    decide +kernel
  obtain ⟨G,hin,hr,hn,ha,h0,_,_,hne⟩ :=
    anchor_ambiguity tuple halfTurn tuple_injective tuple_neg {1} 2 3
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hd
  exact ⟨G,hin,hr,hn,h0,ha 1 rfl,hne⟩

/-- Even on nonzero inputs, an absolute tolerance of 2^(-1517) in
each coordinate can make the scalar labels ambiguous. -/
theorem no_robust_readout (D : Output → ZMod nR) :
    ¬ ∀ k : ZMod nR, k ≠ 0 → ∀ z : Output,
      (∀ j, ‖tuple k j - z j‖ < (1/2 : ℝ)^1517) → D z = k := by
  intro good
  have h1 : D (fun _ => 1) = 1 := by
    apply good 1 (by decide +kernel)
    intro j
    rw [tuple,forward_generator]
    exact (common_approximation j).1
  have h2 : D (fun _ => 1) = -1 := by
    apply good (-1) (by decide +kernel)
    intro j
    rw [tuple,map_neg,forward_generator]
    exact (common_approximation j).2
  exact (by decide +kernel : (1 : ZMod nR) ≠ -1) (h1.symm.trans h2)

/-- Count variable occurrences after expanding repeated subexpressions.
There is no assertion here about the number of distinct gates required. -/
theorem integer_tree_size (e : Expr 70)
    (hreg : ∀ k, e.Regular (tuple k)) (h : ∀ k, e.eval (tuple k) = u k) :
    2^248 < e.leaves ∧ 249 ≤ e.depth := by
  obtain ⟨hsize,hdepth⟩ := integer_formula e hreg h
  refine ⟨?_, hdepth⟩
  by_contra! hs
  exact (show ¬ nR - 1 ≤ 138 * 2^248 by decide +kernel)
    (hsize.trans (Nat.mul_le_mul_left _ hs))

theorem phase_tree_size {ζ : ℂ} (hz : IsPrimitiveRoot ζ nR)
    (e : Expr 70) (hreg : ∀ k, k ≠ 0 → e.Regular (tuple k))
    (h : ∀ k : ZMod nR, k ≠ 0 → e.eval (tuple k) = ζ^k.val) :
    2^248 < e.leaves ∧ 249 ≤ e.depth := by
  obtain ⟨hsize,hdepth⟩ := phase_formula hz e hreg h
  refine ⟨?_,hdepth⟩
  by_contra! hs
  exact (show ¬ nR - 1 ≤ 207 * 2^248 by decide +kernel)
    (hsize.trans (Nat.mul_le_mul_left _ hs))

#print axioms tuple_neg
#print axioms tuple_injective
#print axioms ambiguity
#print axioms no_robust_readout
#print axioms integer_tree_size
#print axioms phase_tree_size

end CompactDualSpectrum.Readout

