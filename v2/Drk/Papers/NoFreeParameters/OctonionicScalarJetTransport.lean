import Drk.Papers.NoFreeParameters.OctonionicCubicEndpoint

/-!
The scalarization step in a proposed identification with the octonionic
primitive layer. The same two genuine Fano automorphisms preserve the real
radial point, metric, and vector-valued boundary bracket. A nonzero scalar
component of that bracket is transported with its selecting vertical vector;
it is not thereby fixed.

In particular the vector-valued radial bracket has an invariant nullspace,
whereas the nullspace of a chosen nonzero scalar component need not be
invariant. These are calculations on the reference octonionic boundary, not
a DRK realization or a counterexample to the full reproductive rule.
-/

noncomputable section
namespace Drk.FPL.OctonionicScalarJetTransport

open OctonionicBoundaryObstruction
open OctonionicCubicEndpoint (kernel normSq normSq_smul ordered_pair_eq_of_kernel_eq)

/-- The real right-multiplication return for a specified primitive coefficient.
No complex scalar field or associative multiplication is used. -/
-- Review role: SUPPORT | OctonionicScalarJetTransport.rightGenerator
def rightGenerator (z : Vertical) (x : Horizontal) : Horizontal :=
  octMul x (0, z)

/-- The standard eight real horizontal directions. -/
-- Review role: SUPPORT | OctonionicScalarJetTransport.horizontalBasis
def horizontalBasis : Fin 8 → Horizontal :=
  ![(1, 0),
    (0, ![1, 0, 0, 0, 0, 0, 0]), (0, ![0, 1, 0, 0, 0, 0, 0]),
    (0, ![0, 0, 1, 0, 0, 0, 0]), (0, ![0, 0, 0, 1, 0, 0, 0]),
    (0, ![0, 0, 0, 0, 1, 0, 0]), (0, ![0, 0, 0, 0, 0, 1, 0]),
    (0, ![0, 0, 0, 0, 0, 0, 1])]

/-- Contract the same boundary bracket against the specified return. -/
-- Review role: SUPPORT | OctonionicScalarJetTransport.primitiveContraction
def primitiveContraction (z : Vertical) : Vertical :=
  ∑ i : Fin 8, beta (horizontalBasis i) (rightGenerator z (horizontalBasis i))

set_option maxHeartbeats 400000 in
private theorem bracket_basis (z : Vertical) (i : Fin 8) :
    beta (horizontalBasis i) (rightGenerator z (horizontalBasis i)) = z := by
  fin_cases i <;> funext j <;> fin_cases j <;>
    dsimp [horizontalBasis, rightGenerator, beta, octMul, octConj, cross, gram] <;>
    simp [Fin.sum_univ_succ]

/-- The full octonionic carrier contributes eight copies of its primitive
coefficient. This is a finite Fano-coordinate calculation, not an invocation
of associativity. -/
-- Review role: MAIN | OctonionicScalarJetTransport.primitiveContraction_eq
theorem primitiveContraction_eq (z : Vertical) :
    primitiveContraction z = (8 : ℝ) • z := by
  simp [primitiveContraction, bracket_basis, ← Nat.cast_smul_eq_nsmul ℝ]

/-- Translate the exact-return nonvanishing argument to the same real
octonionic return: a zero primitive contraction would collapse all returned
kernel pairs to K(0,0). Nonconstancy, not merely K ≠ 0, rules this out.
Identification of this return with a proposed reproductive action remains
explicit in hreturn. -/
-- Review role: MAIN | OctonionicScalarJetTransport.contraction_nonzero_of_kernel_return
theorem contraction_nonzero_of_kernel_return {Y : Type*}
    (z : Vertical) (K : Horizontal → Horizontal → Y)
    (hK : ∃ x y, K x y ≠ K 0 0)
    (hreturn : ∀ x y, K (rightGenerator z x) (rightGenerator z y) = K x y) :
    primitiveContraction z ≠ 0 := by
  intro hzero
  have hz : z = 0 := by
    have hs : (8 : ℝ) • z = 0 := (primitiveContraction_eq z).symm.trans hzero
    exact (smul_eq_zero.mp hs).resolve_left (by norm_num)
  obtain ⟨x, y, hxy⟩ := hK
  apply hxy
  have hx : rightGenerator z x = 0 := by
    subst z
    apply Prod.ext
    · simp [rightGenerator, octMul, gram]
    · funext i
      fin_cases i <;> simp [rightGenerator, octMul, cross]
  have hy : rightGenerator z y = 0 := by
    subst z
    apply Prod.ext
    · simp [rightGenerator, octMul, gram]
    · funext i
      fin_cases i <;> simp [rightGenerator, octMul, cross]
  simpa only [hx, hy] using (hreturn x y).symm

set_option maxHeartbeats 800000 in
-- Review role: SUPPORT | OctonionicScalarJetTransport.pure_sandwich
private theorem pure_sandwich (z u : Vertical) :
    octMul (octConj (0, z)) (octMul (0, u) (0, z)) =
      (0, (2 * gram u z) • z - gram z z • u) := by
  apply Prod.ext
  · dsimp [octMul, octConj, cross, gram]
    simp only [Fin.sum_univ_succ]
    simp
    ring
  · funext j
    fin_cases j <;>
      dsimp [octMul, octConj, cross, gram] <;>
      simp [Fin.sum_univ_succ] <;> ring


-- Review role: SUPPORT | OctonionicScalarJetTransport.right_smul_swap
private theorem right_smul_swap (z u : Vertical) (t : ℝ) :
    rightGenerator z (0, t • u) = octMul (0, u) (0, t • z) := by
  apply Prod.ext
  · dsimp [rightGenerator, octMul, gram]
    simp [Fin.sum_univ_succ]
    ring
  · funext j
    fin_cases j <;> dsimp [rightGenerator, octMul, cross] <;> ring

/-- Even on strictly interior source labels, the literal full-valued endpoint
kernel cannot return under any right-pure generator. Two imaginary half-axis
probes and the real half-axis probe force incompatible Fano sandwich equations.
No nonzero, metric, or invariant-line premise is supplied. This concerns the
specified ordered kernel and action, without a value-frame change or cocycle;
no universal reproductive identification is asserted. -/
-- Review role: MAIN | OctonionicScalarJetTransport.no_exact_right_generator_return
theorem no_exact_right_generator_return (z : Vertical) :
    ¬ (∀ p q, normSq p < 1 → normSq q < 1 →
      kernel (rightGenerator z p) (rightGenerator z q) = kernel p q) := by
  intro hreturn
  have hr : rightGenerator z ((1 / 2 : ℝ), 0) = (0, (1 / 2 : ℝ) • z) := by
    apply Prod.ext
    · simp [rightGenerator, octMul, gram]
    · funext j
      fin_cases j <;> simp [rightGenerator, octMul, cross, Matrix.vecHead, Matrix.vecTail]
  have hfix (u : Vertical) (hu : gram u u = 1) :
      (2 * gram u ((1 / 2 : ℝ) • z)) • ((1 / 2 : ℝ) • z) -
        gram ((1 / 2 : ℝ) • z) ((1 / 2 : ℝ) • z) • u = (1 / 4 : ℝ) • u := by
    have hp : normSq (0, (1 / 2 : ℝ) • u) < 1 := by
      have he : ((0 : ℝ), (1 / 2 : ℝ) • u) = (1 / 2 : ℝ) • ((0 : ℝ), u) := by ext <;> simp
      rw [he, normSq_smul]
      norm_num [normSq, hu]
    have hq : normSq ((1 / 2 : ℝ), 0) < 1 := by norm_num [normSq, gram]
    have hh := ordered_pair_eq_of_kernel_eq (hreturn (0, (1 / 2 : ℝ) • u) ((1 / 2 : ℝ), 0) hp hq)
    rw [hr, right_smul_swap, pure_sandwich] at hh
    have hv := congrArg Prod.snd hh
    have hright : (octMul (octConj ((1 / 2 : ℝ), 0))
        (0, (1 / 2 : ℝ) • u)).2 = (1 / 4 : ℝ) • u := by
      funext j
      fin_cases j <;> dsimp [octMul, octConj, cross] <;> ring
    exact hv.trans hright
  have hu0 : gram (![1, 0, 0, 0, 0, 0, 0] : Vertical) ![1, 0, 0, 0, 0, 0, 0] = 1 := by
    norm_num [gram, Fin.sum_univ_succ]
  have hu1 : gram (![0, 1, 0, 0, 0, 0, 0] : Vertical) ![0, 1, 0, 0, 0, 0, 0] = 1 := by
    norm_num [gram, Fin.sum_univ_succ]
  have hzero := congrFun (hfix ![1, 0, 0, 0, 0, 0, 0] hu0) 0
  have hone' := congrFun (hfix ![0, 1, 0, 0, 0, 0, 0] hu1) 1
  dsimp [gram] at hzero hone'
  simp only [Fin.sum_univ_succ] at hzero hone'
  dsimp at hzero hone'
  simp at hzero hone'
  nlinarith [sq_nonneg (z 2), sq_nonneg (z 3), sq_nonneg (z 4),
    sq_nonneg (z 5), sq_nonneg (z 6)]


/-- Pair the radial boundary bracket with the specified vertical vector. -/
-- Review role: SUPPORT | OctonionicScalarJetTransport.scalarJet
def scalarJet (z : Vertical) (x : Horizontal) : ℝ := gram z (beta (1, 0) x)

/-- The vector-valued radial bracket recovers all seven imaginary coordinates. -/
-- Review role: BRIDGE | OctonionicScalarJetTransport.beta_radial
theorem beta_radial (x : Horizontal) : beta (1, 0) x = x.2 := by
  funext i
  fin_cases i <;> simp [beta, octMul, octConj, cross, Matrix.vecHead, Matrix.vecTail]

/-- Scalarization chooses one real component of that full vertical output. -/
-- Review role: BRIDGE | OctonionicScalarJetTransport.scalarJet_formula
theorem scalarJet_formula (z : Vertical) (x : Horizontal) :
    scalarJet z x = gram z x.2 := by
  rw [scalarJet, beta_radial]

/-- Transport both the input and the scalarizing vector. The value is unchanged. -/
-- Review role: MAIN | OctonionicScalarJetTransport.scalarJet_transport
theorem scalarJet_transport (b : Bool) (z : Vertical) (x : Horizontal) :
    scalarJet (verticalSymmetry b z) (horizontalSymmetry b x) = scalarJet z x := by
  rw [scalarJet_formula, scalarJet_formula]
  exact vertical_preserves_gram b z x.2

/-- The family of scalar nullspaces transports with its selected component. -/
-- Review role: BRIDGE | OctonionicScalarJetTransport.scalarJet_nullspace_transport
theorem scalarJet_nullspace_transport (b : Bool) (z : Vertical) (x : Horizontal) :
    scalarJet (verticalSymmetry b z) (horizontalSymmetry b x) = 0 ↔
      scalarJet z x = 0 := by
  rw [scalarJet_transport]

/-- In contrast, the full vector-valued radial bracket nullspace is fixed. -/
-- Review role: MAIN | OctonionicScalarJetTransport.vector_nullspace_fixed
theorem vector_nullspace_fixed (b : Bool) (x : Horizontal) :
    beta (1, 0) (horizontalSymmetry b x) = 0 ↔ beta (1, 0) x = 0 := by
  rw [beta_radial, beta_radial]
  change verticalSymmetry b x.2 = 0 ↔ x.2 = 0
  exact (verticalSymmetry b).map_eq_zero_iff

/-- A nonzero selected vertical direction gives a genuinely nonzero scalar
readout, so the transport distinction is not caused by a zero functional. -/
-- Review role: MAIN | OctonionicScalarJetTransport.scalarJet_nonzero
theorem scalarJet_nonzero {z : Vertical} (hz : z ≠ 0) :
    ∃ x : Horizontal, scalarJet z x ≠ 0 := by
  have hi : ∃ i, z i ≠ 0 := by
    by_contra! h
    exact hz (funext h)
  obtain ⟨i, hi⟩ := hi
  refine ⟨(0, Pi.single i 1), ?_⟩
  simpa [scalarJet_formula, gram, Pi.single_apply, mul_ite] using hi

/-- Every nonzero radial bracket is moved out of its own real line by one
of the two actual automorphisms, even though the radial input stays fixed. -/
-- Review role: MAIN | OctonionicScalarJetTransport.nonzero_radial_bracket_line_moves
theorem nonzero_radial_bracket_line_moves {z : Vertical} (hz : z ≠ 0) :
    ∃ b : Bool, horizontalSymmetry b (1, 0) = (1, 0) ∧
      beta (1, 0) (horizontalSymmetry b (0, z)) ∉
        Submodule.span ℝ {beta (1, 0) (0, z)} := by
  have hm : ∃ b, verticalSymmetry b z ∉ Submodule.span ℝ {z} := by
    by_contra! h
    exact no_invariant_line (BoundaryInvariantLine.hasInvariantLine_iff.mpr ⟨z, hz, h⟩)
  obtain ⟨b, hb⟩ := hm
  refine ⟨b, horizontal_fixes_real b 1, ?_⟩
  simpa [beta_radial, horizontalSymmetry] using hb

/-- A concrete scalar component loses nullspace invariance under the cycle.
The same cycle is already a checked metric-preserving product automorphism. -/
-- Review role: MAIN | OctonionicScalarJetTransport.scalar_nullspace_not_fixed
theorem scalar_nullspace_not_fixed :
    ¬ (∀ x : Horizontal,
      scalarJet (Pi.single (0 : Fin 7) 1) (horizontalSymmetry true x) = 0 ↔
        scalarJet (Pi.single (0 : Fin 7) 1) x = 0) := by
  intro h
  have hh := (h (0, Pi.single (1 : Fin 7) 1)).mpr
  have hz : scalarJet (Pi.single (0 : Fin 7) 1)
      (0, Pi.single (1 : Fin 7) 1) = 0 := by
    simp [scalarJet_formula, gram, Pi.single_apply]
  have hf := hh hz
  norm_num [scalarJet_formula, gram, horizontalSymmetry, verticalSymmetry,
    cycle, Fin.sum_univ_succ] at hf

end Drk.FPL.OctonionicScalarJetTransport
