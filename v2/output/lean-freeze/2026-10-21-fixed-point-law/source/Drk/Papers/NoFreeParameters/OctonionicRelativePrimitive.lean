import Drk.Papers.NoFreeParameters.OctonionicScalarJetTransport
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
An explicit octonionic analogue of a relative phase calculation, on the full
reference horizontal carrier R + R^7. For a specified unit imaginary axis z,
Phi_z(t)x = (cos t + sin t z) x is a curve of real linear operators. Its
relative comparison is the parenthesized composition Phi_z(a+t)(Phi_z(-a)x).
The same-axis composition law is proved from the Fano coordinates, without
reassociating an arbitrary octonionic product or making the unit sphere a group.

The calculated derivative is LEFT multiplication by z. Contracting its eight
real basis responses against beta(x,y)=Im(conj(x)y) gives -4z; the existing
RIGHT multiplication contraction is 8z. The derivative-defined primitive is
nonzero for unit z and transforms with that selected axis under the actual
Fano automorphisms. At base phase zero its line is not determined by the common initial radial
point and fixed reference boundary structure across this whole family. At a
nonzero base angle the underlying phase point can depend on the selected axis;
the normalized comparison still starts at the identity.

This specifies a phase candidate. It does not identify a Cayley symmetric-pair
return, an actual regenerated DRK successor, or a return of the full-valued
endpoint kernel. Covariance under the external Fano symmetries is not a claim
that the individual phase operators preserve the boundary bracket. No premise
about a full moving state descending to its unmarked boundary is introduced.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.OctonionicRelativePrimitive
open OctonionicBoundaryObstruction OctonionicScalarJetTransport

/-- Real linear LEFT multiplication by the specified imaginary octonion. -/
-- Review role: SUPPORT | OctonionicRelativePrimitive.leftGenerator
def leftGenerator (z : Vertical) : Horizontal →ₗ[ℝ] Horizontal where
  toFun x := octMul (0, z) x
  map_add' x y := by
    apply Prod.ext
    · dsimp [octMul, gram]
      simp only [Fin.sum_univ_succ]
      dsimp
      ring
    · funext j
      fin_cases j <;> dsimp [octMul, cross] <;> ring
  map_smul' r x := by
    apply Prod.ext
    · dsimp [octMul, gram]
      simp only [Fin.sum_univ_succ]
      dsimp
      ring
    · funext j
      fin_cases j <;> dsimp [octMul, cross] <;> ring

set_option maxHeartbeats 800000 in
/-- The same-axis square, calculated with the displayed Fano table. No associativity axiom is used. -/
-- Review role: BRIDGE | OctonionicRelativePrimitive.leftGenerator_sq
theorem leftGenerator_sq (z : Vertical) (x : Horizontal) :
    leftGenerator z (leftGenerator z x) = -(gram z z) • x := by
  apply Prod.ext
  · dsimp [leftGenerator, octMul, gram, cross]
    simp [Fin.sum_univ_succ]
    ring
  · funext j
    fin_cases j <;> dsimp [leftGenerator, octMul, gram, cross] <;>
      simp [Fin.sum_univ_succ] <;> ring

/-- The specified left phase action, with its selected unit axis retained as input. -/
-- Review role: SUPPORT | OctonionicRelativePrimitive.phaseAction
def phaseAction (z : Vertical) (t : ℝ) (x : Horizontal) : Horizontal :=
  octMul (Real.cos t, Real.sin t • z) x

/-- Separate the real scalar and imaginary generator terms of the same action. -/
-- Review role: BRIDGE | OctonionicRelativePrimitive.phaseAction_eq
theorem phaseAction_eq (z : Vertical) (t : ℝ) (x : Horizontal) :
    phaseAction z t x = Real.cos t • x + Real.sin t • leftGenerator z x := by
  apply Prod.ext
  · dsimp [phaseAction, leftGenerator, octMul, gram]
    simp [Fin.sum_univ_succ]
    ring
  · funext j
    fin_cases j <;> dsimp [phaseAction, leftGenerator, octMul, cross] <;> ring

/-- A composition law for this one selected unit axis, not for arbitrary octonionic units. -/
-- Review role: BRIDGE | OctonionicRelativePrimitive.phaseAction_add
theorem phaseAction_add (z : Vertical) (hz : gram z z = 1)
    (s t : ℝ) (x : Horizontal) :
    phaseAction z s (phaseAction z t x) = phaseAction z (s + t) x := by
  simp only [phaseAction_eq, map_add, map_smul, leftGenerator_sq, hz]
  rw [Real.cos_add, Real.sin_add]
  module

/-- Compare phase a+t with phase a by composing the two real operators. Parentheses are part of the definition. -/
-- Review role: SUPPORT | OctonionicRelativePrimitive.relative
def relative (z : Vertical) (a t : ℝ) (x : Horizontal) : Horizontal :=
  phaseAction z (a + t) (phaseAction z (-a) x)

/-- The relative curve is independent of the base angle; the selected axis remains. -/
-- Review role: MAIN | OctonionicRelativePrimitive.relative_eq
theorem relative_eq (z : Vertical) (hz : gram z z = 1)
    (a t : ℝ) (x : Horizontal) :
    relative z a t x = Real.cos t • x + Real.sin t • leftGenerator z x := by
  unfold relative
  rw [phaseAction_add z hz, show a + t + -a = t by ring, phaseAction_eq]

/-- The derivative of the explicitly defined relative comparison is the same left generator. -/
-- Review role: MAIN | OctonionicRelativePrimitive.relative_hasDerivAt
theorem relative_hasDerivAt (z : Vertical) (hz : gram z z = 1)
    (a : ℝ) (x : Horizontal) :
    HasDerivAt (fun t => relative z a t x) (leftGenerator z x) 0 := by
  simpa only [relative_eq z hz, Real.sin_zero, Real.cos_zero, neg_zero,
    zero_smul, one_smul, zero_add] using
      ((Real.hasDerivAt_cos 0).smul_const x).add
        ((Real.hasDerivAt_sin 0).smul_const (leftGenerator z x))

/-- Contract the ordered boundary bracket against all eight real left-generator responses. -/
-- Review role: SUPPORT | OctonionicRelativePrimitive.leftContraction
def leftContraction (z : Vertical) : Vertical :=
  ∑ i : Fin 8, beta (horizontalBasis i) (leftGenerator z (horizontalBasis i))

set_option maxHeartbeats 400000 in
/-- The full octonionic LEFT contraction is -4z, unlike the RIGHT contraction 8z. -/
-- Review role: MAIN | OctonionicRelativePrimitive.leftContraction_eq
theorem leftContraction_eq (z : Vertical) : leftContraction z = (-4 : ℝ) • z := by
  funext j
  fin_cases j <;>
    dsimp [leftContraction, horizontalBasis, leftGenerator, beta, octMul, octConj, cross, gram] <;>
    simp [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] <;> ring


/-- The primitive is read from the actual derivatives of the specified relative curve, not supplied independently. -/
-- Review role: SUPPORT | OctonionicRelativePrimitive.relativePrimitive
def relativePrimitive (z : Vertical) (a : ℝ) : Vertical :=
  ∑ i : Fin 8, beta (horizontalBasis i)
    (deriv (fun t => relative z a t (horizontalBasis i)) 0)

/-- Identify the derivative-defined primitive, including its sign and multiplicity. -/
-- Review role: MAIN | OctonionicRelativePrimitive.relativePrimitive_eq
theorem relativePrimitive_eq (z : Vertical) (hz : gram z z = 1) (a : ℝ) :
    relativePrimitive z a = (-4 : ℝ) • z := by
  unfold relativePrimitive
  simp only [(relative_hasDerivAt z hz a _).deriv]
  exact leftContraction_eq z

/-- Every selected unit axis gives the same initial relative operator. -/
-- Review role: BRIDGE | OctonionicRelativePrimitive.relative_zero
theorem relative_zero (z : Vertical) (hz : gram z z = 1) (a : ℝ) (x : Horizontal) :
    relative z a 0 x = x := by
  simp [relative_eq z hz]

/-- Nonvanishing follows from the calculated primitive and unit-axis condition. -/
-- Review role: MAIN | OctonionicRelativePrimitive.relativePrimitive_ne_zero
theorem relativePrimitive_ne_zero (z : Vertical) (hz : gram z z = 1) (a : ℝ) :
    relativePrimitive z a ≠ 0 := by
  rw [relativePrimitive_eq z hz]
  intro h
  have he : z = 0 := (smul_eq_zero.mp h).resolve_left (by norm_num)
  simp [he, gram] at hz

/-- Transport both the horizontal input and the selected axis under a genuine Fano automorphism. -/
-- Review role: BRIDGE | OctonionicRelativePrimitive.leftGenerator_covariant
theorem leftGenerator_covariant (b : Bool) (z : Vertical) (x : Horizontal) :
    leftGenerator (verticalSymmetry b z) (horizontalSymmetry b x) =
      horizontalSymmetry b (leftGenerator z x) := by
  exact horizontal_preserves_product b (0, z) x

/-- The entire relative family transports with the selected axis. -/
-- Review role: MAIN | OctonionicRelativePrimitive.relative_covariant
theorem relative_covariant (b : Bool) (z : Vertical) (hz : gram z z = 1)
    (a t : ℝ) (x : Horizontal) :
    relative (verticalSymmetry b z) a t (horizontalSymmetry b x) =
      horizontalSymmetry b (relative z a t x) := by
  rw [relative_eq _ ((vertical_preserves_gram b z z).trans hz), relative_eq z hz,
    leftGenerator_covariant, map_add, map_smul, map_smul]

/-- The calculated derivative contraction is covariant, with its selected axis transported. -/
-- Review role: MAIN | OctonionicRelativePrimitive.relativePrimitive_covariant
theorem relativePrimitive_covariant (b : Bool) (z : Vertical) (hz : gram z z = 1)
    (a : ℝ) :
    relativePrimitive (verticalSymmetry b z) a =
      verticalSymmetry b (relativePrimitive z a) := by
  rw [relativePrimitive_eq _ ((vertical_preserves_gram b z z).trans hz),
    relativePrimitive_eq z hz, map_smul]

/-- A genuine boundary symmetry fixes the radial point and moves the primitive out of its own real line. -/
-- Review role: MAIN | OctonionicRelativePrimitive.relativePrimitive_line_moves
theorem relativePrimitive_line_moves (z : Vertical) (hz : gram z z = 1) (a : ℝ) :
    ∃ b : Bool, horizontalSymmetry b (1, 0) = (1, 0) ∧
      relativePrimitive (verticalSymmetry b z) a ∉
        Submodule.span ℝ {relativePrimitive z a} := by
  have hm : ∃ b, verticalSymmetry b (relativePrimitive z a) ∉
      Submodule.span ℝ {relativePrimitive z a} := by
    by_contra! h
    exact no_invariant_line (BoundaryInvariantLine.hasInvariantLine_iff.mpr
      ⟨relativePrimitive z a, relativePrimitive_ne_zero z hz a, h⟩)
  obtain ⟨b, hb⟩ := hm
  exact ⟨b, horizontal_fixes_real b 1, by simpa [relativePrimitive_covariant b z hz a] using hb⟩

/-- On the fixed reference boundary, no line readout of the common initial radial point recovers every selected-axis primitive. This does not rule out readouts using additional moving-state data. -/
-- Review role: MAIN | OctonionicRelativePrimitive.no_initial_point_line_readout
theorem no_initial_point_line_readout :
    ¬ ∃ L : Horizontal → Submodule ℝ Vertical,
      ∀ z : Vertical, gram z z = 1 →
        L (phaseAction z 0 (1, 0)) = Submodule.span ℝ {relativePrimitive z 0} := by
  rintro ⟨L, hL⟩
  let z : Vertical := ![1, 0, 0, 0, 0, 0, 0]
  have hz : gram z z = 1 := by norm_num [z, gram, Fin.sum_univ_succ]
  obtain ⟨b, _, hb⟩ := relativePrimitive_line_moves z hz 0
  have hbz : gram (verticalSymmetry b z) (verticalSymmetry b z) = 1 :=
    (vertical_preserves_gram b z z).trans hz
  have hspan : Submodule.span ℝ {relativePrimitive z 0} =
      Submodule.span ℝ {relativePrimitive (verticalSymmetry b z) 0} := by
    rw [← hL z hz, ← hL _ hbz]
    simp only [phaseAction_eq, Real.cos_zero, Real.sin_zero, one_smul, zero_smul]
  apply hb
  rw [hspan]
  exact Submodule.subset_span (Set.mem_singleton _)

end Drk.FPL.OctonionicRelativePrimitive
