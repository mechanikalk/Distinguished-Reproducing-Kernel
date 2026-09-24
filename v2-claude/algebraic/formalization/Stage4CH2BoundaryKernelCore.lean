import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Stage 4 CH2 Boundary and Kernel Core

This file develops the `CH2`-native boundary and normalized-ball kernel
calculus used by the paper's core geometry:

* one-point compactified Heisenberg boundary;
* standard Siegel null lift;
* abstract and standard Siegel null-join witnesses for vanishing two-point
  Gram determinant;
* finite Heisenberg pair kernel;
* boundary cross-ratio and triple-product readouts;
* finite contact-density coefficient;
* an abstract normalized-ball power-law kernel package.
-/

namespace Drk
namespace UniversalHermitianClosureGeometryCH2
namespace CH2Core

universe u vPair vTriple vCross vContact vKernel

open Complex

/-- The one-point compactified Heisenberg boundary model for `∂CH2`.

`none` is the point at infinity.  `some (zeta,t)` is a finite Heisenberg point
with `zeta : Complex` and `t : Real`. -/
abbrev HeisenbergBoundaryPoint : Type :=
  Option (Complex × ℝ)

/-- The standard Siegel-model Hermitian form on `C^3`, with matrix
`[[0,0,1],[0,1,0],[1,0,0]]`. -/
noncomputable def standardSiegelHermitian
    (z w : Fin 3 -> Complex) : Complex :=
  z 0 * star (w 2) + z 1 * star (w 1) + z 2 * star (w 0)

/-- The standard Siegel coordinate swap `(Z₀,Z₁,Z₂) ↦ (Z₂,Z₁,Z₀)`.

Projectively this is the basic inversion exchanging the finite origin and the
point at infinity. -/
def standardSiegelCoordinateSwap
    (z : Fin 3 -> Complex) : Fin 3 -> Complex :=
  fun i =>
    if i = 0 then z 2
    else if i = 1 then z 1
    else z 0

/-- The standard Siegel form is Hermitian. -/
theorem standardSiegelHermitian_conj_symm
    (z w : Fin 3 -> Complex) :
    standardSiegelHermitian w z =
      star (standardSiegelHermitian z w) := by
  simp [standardSiegelHermitian, mul_comm, add_comm, add_assoc]

/-- The Siegel coordinate swap preserves the standard Siegel Hermitian form. -/
theorem standardSiegelCoordinateSwap_isometry
    (z w : Fin 3 -> Complex) :
    standardSiegelHermitian (standardSiegelCoordinateSwap z)
      (standardSiegelCoordinateSwap w) =
        standardSiegelHermitian z w := by
  simp [standardSiegelCoordinateSwap, standardSiegelHermitian]
  ring

/-- The standard Siegel form is linear in the left slot. -/
theorem standardSiegelHermitian_smul_left
    (lam : Complex) (z w : Fin 3 -> Complex) :
    standardSiegelHermitian (fun i => lam * z i) w =
      lam * standardSiegelHermitian z w := by
  simp [standardSiegelHermitian]
  ring

/-- The standard Siegel form is conjugate-linear in the right slot. -/
theorem standardSiegelHermitian_smul_right
    (mu : Complex) (z w : Fin 3 -> Complex) :
    standardSiegelHermitian z (fun i => mu * w i) =
      star mu * standardSiegelHermitian z w := by
  simp [standardSiegelHermitian]
  ring

/-- Simultaneous scalar rescaling of the two slots of the standard Siegel
form. -/
theorem standardSiegelHermitian_smul_smul
    (lam mu : Complex) (z w : Fin 3 -> Complex) :
    standardSiegelHermitian (fun i => lam * z i) (fun i => mu * w i) =
      lam * star mu * standardSiegelHermitian z w := by
  rw [standardSiegelHermitian_smul_left]
  rw [standardSiegelHermitian_smul_right]
  ring

/-- The diagonal value of the standard Siegel form is fixed by conjugation. -/
theorem standardSiegelHermitian_self_star
    (z : Fin 3 -> Complex) :
    star (standardSiegelHermitian z z) =
      standardSiegelHermitian z z := by
  exact (standardSiegelHermitian_conj_symm z z).symm

/-- The two-by-two Gram determinant for the standard Siegel form. -/
noncomputable def standardSiegelGramDet2
    (z w : Fin 3 -> Complex) : Complex :=
  standardSiegelHermitian z z * standardSiegelHermitian w w
    - standardSiegelHermitian z w * standardSiegelHermitian w z

/-- The non-null pair denominator for the standard Siegel form. -/
noncomputable def standardSiegelPairDenominator
    (z w : Fin 3 -> Complex) : Complex :=
  standardSiegelHermitian z z * standardSiegelHermitian w w

/-- Ordinary projective equivalence for standard Siegel representatives. -/
def standardSiegelProjectivelyEquivalent
    (z w : Fin 3 -> Complex) : Prop :=
  ∃ lam : Complex, lam ≠ 0 ∧ w = fun i => lam * z i

/-- Null-join witness for a pair of standard Siegel representatives.

When the two-by-two Gram determinant vanishes, this vector is null.  If it is
also nonzero, it is the projective null direction in the two-vector join. -/
noncomputable def standardSiegelJoinNullWitness
    (z w : Fin 3 -> Complex) : Fin 3 -> Complex :=
  fun i =>
    standardSiegelHermitian z z * w i
      - standardSiegelHermitian w z * z i

/-- The join witness has self-pairing equal to the diagonal value of `z` times
the two-by-two Gram determinant. -/
theorem standardSiegelJoinNullWitness_self
    (z w : Fin 3 -> Complex) :
    standardSiegelHermitian (standardSiegelJoinNullWitness z w)
      (standardSiegelJoinNullWitness z w) =
        standardSiegelHermitian z z * standardSiegelGramDet2 z w := by
  simp [standardSiegelHermitian, standardSiegelJoinNullWitness,
    standardSiegelGramDet2]
  ring

/-- Vanishing Gram determinant makes the join witness null. -/
theorem standardSiegelJoinNullWitness_null_of_gramDet2_eq_zero
    {z w : Fin 3 -> Complex}
    (hdet : standardSiegelGramDet2 z w = 0) :
    standardSiegelHermitian (standardSiegelJoinNullWitness z w)
      (standardSiegelJoinNullWitness z w) = 0 := by
  rw [standardSiegelJoinNullWitness_self, hdet, mul_zero]

/-- If the standard Siegel join witness vanishes on the non-null pair domain,
then the two representatives were already projectively equivalent. -/
theorem standardSiegelProjectivelyEquivalent_of_joinNullWitness_eq_zero
    {z w : Fin 3 -> Complex}
    (hden : standardSiegelPairDenominator z w ≠ 0)
    (hwit : standardSiegelJoinNullWitness z w = 0) :
    standardSiegelProjectivelyEquivalent z w := by
  let hzz := standardSiegelHermitian z z
  let hwz := standardSiegelHermitian w z
  let hww := standardSiegelHermitian w w
  have hzz_ne : hzz ≠ 0 := by
    intro hzero
    apply hden
    simp [standardSiegelPairDenominator, hzz, hzero]
  let lam : Complex := hwz / hzz
  have hw_eq : w = fun i => lam * z i := by
    funext i
    have hcoord :
        hzz * w i - hwz * z i = 0 := by
      simpa [standardSiegelJoinNullWitness, hzz, hwz] using congrFun hwit i
    have hmul : hzz * w i = hwz * z i := sub_eq_zero.mp hcoord
    apply mul_left_cancel₀ hzz_ne
    calc
      hzz * w i = hwz * z i := hmul
      _ = hzz * (lam * z i) := by
        change hwz * z i = hzz * ((hwz / hzz) * z i)
        field_simp [hzz_ne]
  have hww_ne : hww ≠ 0 := by
    intro hzero
    apply hden
    simp [standardSiegelPairDenominator, hww, hzero]
  have hlam_ne : lam ≠ 0 := by
    intro hlam
    apply hww_ne
    simp [hww, hw_eq, standardSiegelHermitian, hlam]
  exact ⟨lam, hlam_ne, hw_eq⟩

/-- On the non-null pair domain, distinct standard Siegel projective points have
a nonzero null-join witness. -/
theorem standardSiegelJoinNullWitness_ne_zero_of_not_projectivelyEquivalent
    {z w : Fin 3 -> Complex}
    (hden : standardSiegelPairDenominator z w ≠ 0)
    (hdistinct : ¬ standardSiegelProjectivelyEquivalent z w) :
    standardSiegelJoinNullWitness z w ≠ 0 := by
  intro hwit
  exact hdistinct
    (standardSiegelProjectivelyEquivalent_of_joinNullWitness_eq_zero hden hwit)

/-- The scalar norm weight used by the projective join interface. -/
noncomputable def hermitianJoinScalarWeight (lam : Complex) : Complex :=
  lam * star lam

theorem hermitianJoin_star_ne_zero_of_ne_zero {z : Complex} (hz : z ≠ 0) :
    star z ≠ 0 := by
  intro hstar
  apply hz
  have h := congrArg star hstar
  simpa using h

theorem hermitianJoinScalarWeight_ne_zero_of_ne_zero {lam : Complex}
    (hlam : lam ≠ 0) :
    hermitianJoinScalarWeight lam ≠ 0 :=
  mul_ne_zero hlam (hermitianJoin_star_ne_zero_of_ne_zero hlam)

theorem hermitianJoin_ne_zero_of_scalarWeight_ne_zero {lam : Complex}
    (hweight : hermitianJoinScalarWeight lam ≠ 0) :
    lam ≠ 0 := by
  intro hlam
  apply hweight
  simp [hermitianJoinScalarWeight, hlam]

theorem hermitianJoinScalarWeight_one_ne_zero :
    hermitianJoinScalarWeight 1 ≠ 0 := by
  simp [hermitianJoinScalarWeight]

theorem hermitianJoinScalarWeight_inv_ne_zero {lam : Complex}
    (hweight : hermitianJoinScalarWeight lam ≠ 0) :
    hermitianJoinScalarWeight lam⁻¹ ≠ 0 :=
  hermitianJoinScalarWeight_ne_zero_of_ne_zero
    (inv_ne_zero (hermitianJoin_ne_zero_of_scalarWeight_ne_zero hweight))

theorem hermitianJoinScalarWeight_mul_ne_zero {lam mu : Complex}
    (hlam : hermitianJoinScalarWeight lam ≠ 0)
    (hmu : hermitianJoinScalarWeight mu ≠ 0) :
    hermitianJoinScalarWeight (lam * mu) ≠ 0 :=
  hermitianJoinScalarWeight_ne_zero_of_ne_zero
    (mul_ne_zero (hermitianJoin_ne_zero_of_scalarWeight_ne_zero hlam)
      (hermitianJoin_ne_zero_of_scalarWeight_ne_zero hmu))

/-- A lightweight additive Hermitian interface for the null-join witness.

This is deliberately separate from the application bridge.  It records only
the algebra needed to prove that vanishing two-point Gram determinant produces
a null vector candidate in the join of two representatives. -/
structure HermitianJoinForm where
  V : Type u
  add : V -> V -> V
  neg : V -> V
  zero : V
  smul : Complex -> V -> V
  h : V -> V -> Complex
  smul_one : ∀ z : V, smul 1 z = z
  smul_mul : ∀ (lam mu : Complex) (z : V),
    smul lam (smul mu z) = smul (lam * mu) z
  smul_left_cancel₀ :
    ∀ {lam : Complex} {z w : V}, lam ≠ 0 -> smul lam z = smul lam w -> z = w
  nonzero : V -> Prop
  nonzero_iff_ne_zero : ∀ z : V, nonzero z ↔ z ≠ zero
  nonzero_smul :
    ∀ {lam : Complex} {z : V},
      hermitianJoinScalarWeight lam ≠ 0 -> nonzero z -> nonzero (smul lam z)
  sub_eq_zero_iff_eq : ∀ x y : V, add x (neg y) = zero ↔ x = y
  h_add_left : ∀ x y z : V, h (add x y) z = h x z + h y z
  h_neg_left : ∀ x z : V, h (neg x) z = -h x z
  h_smul_left : ∀ (lam : Complex) (z w : V), h (smul lam z) w = lam * h z w
  h_add_right : ∀ x y z : V, h x (add y z) = h x y + h x z
  h_neg_right : ∀ x z : V, h x (neg z) = -h x z
  h_smul_right : ∀ (mu : Complex) (z w : V), h z (smul mu w) = star mu * h z w
  hermitian : ∀ z w : V, h w z = star (h z w)

namespace HermitianJoinForm

variable (H : HermitianJoinForm)

/-- Projective equivalence for the join interface. -/
def ProjectivelyEquivalent (z w : H.V) : Prop :=
  ∃ lam : Complex,
    hermitianJoinScalarWeight lam ≠ 0 ∧ w = H.smul lam z

theorem projectivelyEquivalent_refl (z : H.V) :
    H.ProjectivelyEquivalent z z := by
  refine ⟨1, hermitianJoinScalarWeight_one_ne_zero, ?_⟩
  rw [H.smul_one]

theorem projectivelyEquivalent_symm {z w : H.V}
    (hzw : H.ProjectivelyEquivalent z w) :
    H.ProjectivelyEquivalent w z := by
  rcases hzw with ⟨lam, hlam, hw⟩
  refine ⟨lam⁻¹, hermitianJoinScalarWeight_inv_ne_zero hlam, ?_⟩
  have hlam0 : lam ≠ 0 := hermitianJoin_ne_zero_of_scalarWeight_ne_zero hlam
  have hscale : lam⁻¹ * lam = 1 := inv_mul_cancel₀ hlam0
  calc
    z = H.smul 1 z := by rw [H.smul_one]
    _ = H.smul (lam⁻¹ * lam) z := by rw [hscale]
    _ = H.smul lam⁻¹ (H.smul lam z) := by rw [H.smul_mul]
    _ = H.smul lam⁻¹ w := by rw [← hw]

theorem projectivelyEquivalent_trans {x y z : H.V}
    (hxy : H.ProjectivelyEquivalent x y)
    (hyz : H.ProjectivelyEquivalent y z) :
    H.ProjectivelyEquivalent x z := by
  rcases hxy with ⟨lam, hlam, hy⟩
  rcases hyz with ⟨mu, hmu, hz⟩
  refine ⟨mu * lam, hermitianJoinScalarWeight_mul_ne_zero hmu hlam, ?_⟩
  rw [hz, hy, H.smul_mul]

/-- Projective setoid for the join interface. -/
def projectiveSetoid : Setoid H.V where
  r := H.ProjectivelyEquivalent
  iseqv := {
    refl := H.projectivelyEquivalent_refl
    symm := by
      intro _ _ h
      exact H.projectivelyEquivalent_symm h
    trans := by
      intro _ _ _ hxy hyz
      exact H.projectivelyEquivalent_trans hxy hyz
  }

/-- Subtraction from the additive operations. -/
def sub (x y : H.V) : H.V :=
  H.add x (H.neg y)

/-- Two-by-two Gram determinant for the join-form interface. -/
def gramDet2 (z w : H.V) : Complex :=
  H.h z z * H.h w w - H.h z w * H.h w z

/-- Pair denominator for the join-form interface. -/
def pairDenominator (z w : H.V) : Complex :=
  H.h z z * H.h w w

/-- Representative-level Hermitian quadrance in the join-form interface. -/
noncomputable def quadrance (z w : H.V) : Complex :=
  H.gramDet2 z w / H.pairDenominator z w

/-- Abstract null-join witness `h(z,z) w - h(w,z) z`. -/
def joinNullWitness (z w : H.V) : H.V :=
  H.sub (H.smul (H.h z z) w) (H.smul (H.h w z) z)

/-- The representative join relation generated by two vectors.

The order is chosen to match the null-join witness without requiring
commutativity of the abstract additive operation. -/
def IsInTwoVectorJoin (v z w : H.V) : Prop :=
  ∃ alpha beta : Complex,
    v = H.sub (H.smul beta w) (H.smul alpha z)

/-- A null representative produced inside the join of two vectors. -/
structure NullJoinRepresentative (z w : H.V) where
  vec : H.V
  is_null : H.h vec vec = 0
  lies_in_join : H.IsInTwoVectorJoin vec z w

/-- A nonzero null representative produced inside a two-vector join. -/
structure NullJoinProjectiveRepresentative (z w : H.V) where
  vec : H.V
  nonzero : H.nonzero vec
  is_null : H.h vec vec = 0
  lies_in_join : H.IsInTwoVectorJoin vec z w

namespace NullJoinProjectiveRepresentative

variable {H}

/-- Equivalence of null-join projective representatives. -/
def Equivalent {z w : H.V}
    (A B : H.NullJoinProjectiveRepresentative z w) : Prop :=
  H.ProjectivelyEquivalent A.vec B.vec

theorem equivalent_refl {z w : H.V}
    (A : H.NullJoinProjectiveRepresentative z w) :
    Equivalent A A :=
  H.projectivelyEquivalent_refl A.vec

theorem equivalent_symm {z w : H.V}
    {A B : H.NullJoinProjectiveRepresentative z w}
    (hAB : Equivalent A B) :
    Equivalent B A :=
  H.projectivelyEquivalent_symm hAB

theorem equivalent_trans {z w : H.V}
    {A B C : H.NullJoinProjectiveRepresentative z w}
    (hAB : Equivalent A B) (hBC : Equivalent B C) :
    Equivalent A C :=
  H.projectivelyEquivalent_trans hAB hBC

/-- Setoid for nonzero projective null-join representatives. -/
def setoid {z w : H.V} :
    Setoid (H.NullJoinProjectiveRepresentative z w) where
  r := Equivalent
  iseqv := {
    refl := equivalent_refl
    symm := by
      intro _ _ h
      exact equivalent_symm h
    trans := by
      intro _ _ _ h₁ h₂
      exact equivalent_trans h₁ h₂
  }

end NullJoinProjectiveRepresentative

/-- Quotient-level projective null point obtained from the join of two fixed
representatives. -/
def NullJoinProjectivePoint (z w : H.V) : Type u :=
  Quot (NullJoinProjectiveRepresentative.setoid (H := H) (z := z) (w := w))

theorem diagonal_star (z : H.V) :
    star (H.h z z) = H.h z z := by
  exact (H.hermitian z z).symm

theorem star_pair_reverse (z w : H.V) :
    star (H.h w z) = H.h z w := by
  rw [H.hermitian z w, star_star]

/-- The abstract join witness has self-pairing `h(z,z) Delta(z,w)`. -/
theorem joinNullWitness_self (z w : H.V) :
    H.h (H.joinNullWitness z w) (H.joinNullWitness z w) =
      H.h z z * H.gramDet2 z w := by
  simp [joinNullWitness, sub, gramDet2, H.h_add_left, H.h_add_right,
    H.h_neg_left, H.h_neg_right, H.h_smul_left, H.h_smul_right,
    H.diagonal_star, H.star_pair_reverse]
  ring

/-- Vanishing two-point Gram determinant makes the abstract join witness null.
-/
theorem joinNullWitness_null_of_gramDet2_eq_zero
    {z w : H.V} (hdet : H.gramDet2 z w = 0) :
    H.h (H.joinNullWitness z w) (H.joinNullWitness z w) = 0 := by
  rw [H.joinNullWitness_self, hdet, mul_zero]

/-- The abstract join witness is visibly in the two-vector join. -/
theorem joinNullWitness_in_twoVectorJoin (z w : H.V) :
    H.IsInTwoVectorJoin (H.joinNullWitness z w) z w := by
  exact ⟨H.h w z, H.h z z, rfl⟩

/-- If the abstract join witness vanishes on the non-null pair domain, then the
two representatives were already projectively equivalent.

This is the vector-space version of the concrete standard Siegel criterion
above.  The extra cancellation axioms in `HermitianJoinForm` are exactly what
is needed to divide the equality
`h(z,z) w = h(w,z) z` by the nonzero scalar `h(z,z)`. -/
theorem projectivelyEquivalent_of_joinNullWitness_eq_zero
    {z w : H.V}
    (hden : H.pairDenominator z w ≠ 0)
    (hwit : H.joinNullWitness z w = H.zero) :
    H.ProjectivelyEquivalent z w := by
  let hzz := H.h z z
  let hwz := H.h w z
  let hww := H.h w w
  have hzz_ne : hzz ≠ 0 := by
    intro hzero
    apply hden
    simp [pairDenominator, hzz, hzero]
  have hww_ne : hww ≠ 0 := by
    intro hzero
    apply hden
    simp [pairDenominator, hww, hzero]
  let lam : Complex := hwz / hzz
  have hscaled : H.smul hzz w = H.smul hwz z := by
    exact (H.sub_eq_zero_iff_eq (H.smul hzz w) (H.smul hwz z)).mp
      (by simpa [joinNullWitness, sub, hzz, hwz] using hwit)
  have hw_eq : w = H.smul lam z := by
    apply H.smul_left_cancel₀ hzz_ne
    calc
      H.smul hzz w = H.smul hwz z := hscaled
      _ = H.smul (hzz * lam) z := by
        change H.smul hwz z = H.smul (hzz * (hwz / hzz)) z
        field_simp [hzz_ne]
      _ = H.smul hzz (H.smul lam z) := by
        rw [H.smul_mul]
  have hlam_ne : lam ≠ 0 := by
    intro hlam
    apply hww_ne
    calc
      hww = H.h (H.smul lam z) (H.smul lam z) := by
        simp [hww, hw_eq]
      _ = 0 := by
        simp [H.h_smul_left, H.h_smul_right, hlam]
  exact ⟨lam, hermitianJoinScalarWeight_ne_zero_of_ne_zero hlam_ne, hw_eq⟩

/-- On the non-null pair domain, projectively distinct abstract representatives
have a join witness which is not the additive zero vector. -/
theorem joinNullWitness_ne_zero_of_not_projectivelyEquivalent
    {z w : H.V}
    (hden : H.pairDenominator z w ≠ 0)
    (hdistinct : ¬ H.ProjectivelyEquivalent z w) :
    H.joinNullWitness z w ≠ H.zero := by
  intro hwit
  exact hdistinct
    (H.projectivelyEquivalent_of_joinNullWitness_eq_zero hden hwit)

/-- Projective distinctness turns the abstract join witness into a nonzero
representative, using the `nonzero` predicate supplied by the interface. -/
theorem joinNullWitness_nonzero_of_not_projectivelyEquivalent
    {z w : H.V}
    (hden : H.pairDenominator z w ≠ 0)
    (hdistinct : ¬ H.ProjectivelyEquivalent z w) :
    H.nonzero (H.joinNullWitness z w) :=
  (H.nonzero_iff_ne_zero (H.joinNullWitness z w)).2
    (H.joinNullWitness_ne_zero_of_not_projectivelyEquivalent hden hdistinct)

/-- On the non-null pair domain, zero quadrance is equivalent to vanishing
two-point Gram determinant. -/
theorem quadrance_eq_zero_iff_gramDet2_eq_zero
    {z w : H.V} (hden : H.pairDenominator z w ≠ 0) :
    H.quadrance z w = 0 ↔ H.gramDet2 z w = 0 := by
  rw [quadrance, div_eq_zero_iff]
  constructor
  · intro hzero
    rcases hzero with hgram | hden_zero
    · exact hgram
    · exact False.elim (hden hden_zero)
  · intro hgram
    exact Or.inl hgram

/-- Vanishing Gram determinant gives a null representative in the two-vector
join. -/
def nullJoinRepresentativeOfGramDet2EqZero
    {z w : H.V} (hdet : H.gramDet2 z w = 0) :
    H.NullJoinRepresentative z w where
  vec := H.joinNullWitness z w
  is_null := H.joinNullWitness_null_of_gramDet2_eq_zero hdet
  lies_in_join := H.joinNullWitness_in_twoVectorJoin z w

/-- Zero representative-level quadrance gives a null representative in the
two-vector join. -/
noncomputable def nullJoinRepresentativeOfQuadranceEqZero
    {z w : H.V} (hden : H.pairDenominator z w ≠ 0)
    (hq : H.quadrance z w = 0) :
    H.NullJoinRepresentative z w :=
  H.nullJoinRepresentativeOfGramDet2EqZero
    ((H.quadrance_eq_zero_iff_gramDet2_eq_zero hden).mp hq)

/-- Vanishing Gram determinant and nonzero witness give a projective
null-join representative. -/
def nullJoinProjectiveRepresentativeOfGramDet2EqZero
    {z w : H.V} (hdet : H.gramDet2 z w = 0)
    (hnonzero : H.nonzero (H.joinNullWitness z w)) :
    H.NullJoinProjectiveRepresentative z w where
  vec := H.joinNullWitness z w
  nonzero := hnonzero
  is_null := H.joinNullWitness_null_of_gramDet2_eq_zero hdet
  lies_in_join := H.joinNullWitness_in_twoVectorJoin z w

/-- Zero representative-level quadrance and nonzero witness give a projective
null-join representative. -/
noncomputable def nullJoinProjectiveRepresentativeOfQuadranceEqZero
    {z w : H.V} (hden : H.pairDenominator z w ≠ 0)
    (hq : H.quadrance z w = 0)
    (hnonzero : H.nonzero (H.joinNullWitness z w)) :
    H.NullJoinProjectiveRepresentative z w :=
  H.nullJoinProjectiveRepresentativeOfGramDet2EqZero
    ((H.quadrance_eq_zero_iff_gramDet2_eq_zero hden).mp hq) hnonzero

/-- Quotient-level projective null-join point from zero representative-level
quadrance and a nonzero witness condition. -/
noncomputable def nullJoinProjectivePointOfQuadranceEqZero
    {z w : H.V} (hden : H.pairDenominator z w ≠ 0)
    (hq : H.quadrance z w = 0)
    (hnonzero : H.nonzero (H.joinNullWitness z w)) :
    H.NullJoinProjectivePoint z w :=
  Quot.mk (NullJoinProjectiveRepresentative.setoid (H := H) (z := z) (w := w))
    (H.nullJoinProjectiveRepresentativeOfQuadranceEqZero hden hq hnonzero)

/-- Zero quadrance for projectively distinct non-null representatives gives a
projective null-join representative without a separate witness-nonzero
hypothesis. -/
noncomputable def nullJoinProjectiveRepresentativeOfQuadranceEqZeroDistinct
    {z w : H.V} (hden : H.pairDenominator z w ≠ 0)
    (hq : H.quadrance z w = 0)
    (hdistinct : ¬ H.ProjectivelyEquivalent z w) :
    H.NullJoinProjectiveRepresentative z w :=
  H.nullJoinProjectiveRepresentativeOfQuadranceEqZero hden hq
    (H.joinNullWitness_nonzero_of_not_projectivelyEquivalent hden hdistinct)

/-- Quotient-level projective null-join point from zero quadrance and
projective distinctness. -/
noncomputable def nullJoinProjectivePointOfQuadranceEqZeroDistinct
    {z w : H.V} (hden : H.pairDenominator z w ≠ 0)
    (hq : H.quadrance z w = 0)
    (hdistinct : ¬ H.ProjectivelyEquivalent z w) :
    H.NullJoinProjectivePoint z w :=
  Quot.mk (NullJoinProjectiveRepresentative.setoid (H := H) (z := z) (w := w))
    (H.nullJoinProjectiveRepresentativeOfQuadranceEqZeroDistinct
      hden hq hdistinct)

end HermitianJoinForm

/-- Finite Heisenberg lift:
`(zeta,t) ↦ ((-|zeta|^2 + i t)/2, zeta, 1)`. -/
noncomputable def standardFiniteHeisenbergLift
    (p : Complex × ℝ) : Fin 3 -> Complex :=
  fun i =>
    if i = 0 then
      (-((Complex.normSq p.1 : ℝ) : Complex) + Complex.I * (p.2 : Complex)) / 2
    else if i = 1 then
      p.1
    else
      1

/-- Standard lift of the compactified Heisenberg boundary. -/
noncomputable def standardHeisenbergLift :
    HeisenbergBoundaryPoint -> Fin 3 -> Complex
  | none =>
      fun i => if i = 0 then 1 else 0
  | some p =>
      standardFiniteHeisenbergLift p

/-- The finite Heisenberg lift is null for the standard Siegel Hermitian form.
-/
theorem standardFiniteHeisenbergLift_null (p : Complex × ℝ) :
    standardSiegelHermitian (standardFiniteHeisenbergLift p)
      (standardFiniteHeisenbergLift p) = 0 := by
  simp [standardSiegelHermitian, standardFiniteHeisenbergLift,
    Complex.mul_conj]
  ring

/-- The point at infinity is null for the standard Siegel Hermitian form. -/
theorem standardHeisenbergLift_infinity_null :
    standardSiegelHermitian (standardHeisenbergLift none)
      (standardHeisenbergLift none) = 0 := by
  simp [standardSiegelHermitian, standardHeisenbergLift]

/-- Every standard Heisenberg lift is null. -/
theorem standardHeisenbergLift_null (p : HeisenbergBoundaryPoint) :
    standardSiegelHermitian (standardHeisenbergLift p)
      (standardHeisenbergLift p) = 0 := by
  cases p with
  | none =>
      exact standardHeisenbergLift_infinity_null
  | some q =>
      exact standardFiniteHeisenbergLift_null q

/-- The finite Heisenberg pair kernel induced by the standard Siegel form. -/
noncomputable def standardFiniteHeisenbergPairKernel
    (p q : Complex × ℝ) : Complex :=
  p.1 * star q.1
    - (((Complex.normSq p.1 : ℝ) : Complex) +
        ((Complex.normSq q.1 : ℝ) : Complex)) / 2
    + Complex.I * ((p.2 : Complex) - (q.2 : Complex)) / 2

/-- Pairing formula for two finite Heisenberg lifts. -/
theorem standardFiniteHeisenbergLift_pair
    (p q : Complex × ℝ) :
    standardSiegelHermitian (standardFiniteHeisenbergLift p)
      (standardFiniteHeisenbergLift q) =
        p.1 * star q.1
          - (((Complex.normSq p.1 : ℝ) : Complex) +
              ((Complex.normSq q.1 : ℝ) : Complex)) / 2
          + Complex.I * ((p.2 : Complex) - (q.2 : Complex)) / 2 := by
  simp [standardSiegelHermitian, standardFiniteHeisenbergLift]
  ring

/-- Pairing formula for two finite Heisenberg lifts, using the named kernel. -/
theorem standardFiniteHeisenbergLift_pairKernel
    (p q : Complex × ℝ) :
    standardSiegelHermitian (standardFiniteHeisenbergLift p)
      (standardFiniteHeisenbergLift q) =
        standardFiniteHeisenbergPairKernel p q := by
  simpa [standardFiniteHeisenbergPairKernel] using
    standardFiniteHeisenbergLift_pair p q

/-- Infinity pairs with every finite Heisenberg lift with value `1` on the
left. -/
theorem standardHeisenbergLift_infinity_pair_left
    (p : Complex × ℝ) :
    standardSiegelHermitian (standardHeisenbergLift none)
      (standardHeisenbergLift (some p)) = 1 := by
  simp [standardSiegelHermitian, standardHeisenbergLift,
    standardFiniteHeisenbergLift]

/-- Infinity pairs with every finite Heisenberg lift with value `1` on the
right. -/
theorem standardHeisenbergLift_infinity_pair_right
    (p : Complex × ℝ) :
    standardSiegelHermitian (standardHeisenbergLift (some p))
      (standardHeisenbergLift none) = 1 := by
  simp [standardSiegelHermitian, standardHeisenbergLift,
    standardFiniteHeisenbergLift]

/-- Standard Hermitian pairing of compactified Heisenberg boundary points. -/
noncomputable def standardHeisenbergPairing
    (p q : HeisenbergBoundaryPoint) : Complex :=
  standardSiegelHermitian (standardHeisenbergLift p)
    (standardHeisenbergLift q)

/-- Every standard Heisenberg boundary lift is self-null. -/
theorem standardHeisenbergPairing_self
    (p : HeisenbergBoundaryPoint) :
    standardHeisenbergPairing p p = 0 :=
  standardHeisenbergLift_null p

/-- The standard Heisenberg boundary pairing is Hermitian. -/
theorem standardHeisenbergPairing_conj_symm
    (p q : HeisenbergBoundaryPoint) :
    standardHeisenbergPairing q p =
      star (standardHeisenbergPairing p q) :=
  standardSiegelHermitian_conj_symm
    (standardHeisenbergLift p) (standardHeisenbergLift q)

/-- Finite-pair formula for the standard Heisenberg boundary pairing. -/
theorem standardHeisenbergPairing_finiteKernel
    (p q : Complex × ℝ) :
    standardHeisenbergPairing (some p) (some q) =
      standardFiniteHeisenbergPairKernel p q := by
  simpa [standardHeisenbergPairing, standardFiniteHeisenbergPairKernel] using
    standardFiniteHeisenbergLift_pair p q

/-- Infinity-left formula for the standard Heisenberg boundary pairing. -/
theorem standardHeisenbergPairing_infinity_left
    (p : Complex × ℝ) :
    standardHeisenbergPairing none (some p) = 1 :=
  standardHeisenbergLift_infinity_pair_left p

/-- Infinity-right formula for the standard Heisenberg boundary pairing. -/
theorem standardHeisenbergPairing_infinity_right
    (p : Complex × ℝ) :
    standardHeisenbergPairing (some p) none = 1 :=
  standardHeisenbergLift_infinity_pair_right p

/-- Boundary cross-ratio readout built from the standard Heisenberg pairing. -/
noncomputable def standardHeisenbergBoundaryCrossRatio
    (a b c d : HeisenbergBoundaryPoint) : Complex :=
  standardHeisenbergPairing c a * standardHeisenbergPairing d b /
    (standardHeisenbergPairing d a * standardHeisenbergPairing c b)

/-- Boundary triple-product readout built from the standard Heisenberg pairing,
with the Cartan sign convention. -/
noncomputable def standardHeisenbergBoundaryTripleProduct
    (a b c : HeisenbergBoundaryPoint) : Complex :=
  - (standardHeisenbergPairing a b * standardHeisenbergPairing b c *
      standardHeisenbergPairing c a)

/-- With the first boundary point at infinity, the Cartan triple-product
readout reduces to the negative finite Heisenberg pairing. -/
theorem standardHeisenbergBoundaryTripleProduct_infinity_left
    (p q : Complex × ℝ) :
    standardHeisenbergBoundaryTripleProduct none (some p) (some q) =
      - standardHeisenbergPairing (some p) (some q) := by
  simp [standardHeisenbergBoundaryTripleProduct,
    standardHeisenbergPairing, standardSiegelHermitian,
    standardHeisenbergLift, standardFiniteHeisenbergLift]

/-- With the first boundary point at infinity, the Cartan triple-product
readout reduces to the negative named finite Heisenberg pair kernel. -/
theorem standardHeisenbergBoundaryTripleProduct_infinity_left_finiteKernel
    (p q : Complex × ℝ) :
    standardHeisenbergBoundaryTripleProduct none (some p) (some q) =
      - standardFiniteHeisenbergPairKernel p q := by
  rw [standardHeisenbergBoundaryTripleProduct_infinity_left]
  rw [standardHeisenbergPairing_finiteKernel]

/-- With the first cross-ratio point at infinity, the standard Heisenberg
cross-ratio reduces to a quotient of finite pairings. -/
theorem standardHeisenbergBoundaryCrossRatio_infinity_first
    (b c d : Complex × ℝ) :
    standardHeisenbergBoundaryCrossRatio none (some b) (some c) (some d) =
      standardHeisenbergPairing (some d) (some b) /
        standardHeisenbergPairing (some c) (some b) := by
  simp [standardHeisenbergBoundaryCrossRatio,
    standardHeisenbergPairing, standardSiegelHermitian,
    standardHeisenbergLift, standardFiniteHeisenbergLift]

/-- With the first cross-ratio point at infinity, the standard Heisenberg
cross-ratio reduces to a quotient of named finite pair kernels. -/
theorem standardHeisenbergBoundaryCrossRatio_infinity_first_finiteKernel
    (b c d : Complex × ℝ) :
    standardHeisenbergBoundaryCrossRatio none (some b) (some c) (some d) =
      standardFiniteHeisenbergPairKernel d b /
        standardFiniteHeisenbergPairKernel c b := by
  rw [standardHeisenbergBoundaryCrossRatio_infinity_first]
  rw [standardHeisenbergPairing_finiteKernel]
  rw [standardHeisenbergPairing_finiteKernel]

/-- Finite-chart Heisenberg contact-volume density for
`theta = dt + 2 Im(conj zeta dzeta)`.  Relative to `dt dx dy`, this is the
coefficient of `theta wedge dtheta`. -/
def standardFiniteHeisenbergContactVolumeDensity
    (_p : Complex × ℝ) : ℝ :=
  4

/-- Coefficients of a real one-form in coordinates `(t,x,y)`, ordered as
`dt`, `dx`, `dy`. -/
structure RealThreeOneForm where
  dtCoeff : ℝ
  dxCoeff : ℝ
  dyCoeff : ℝ

@[ext]
theorem RealThreeOneForm.ext {α β : RealThreeOneForm}
    (hdt : α.dtCoeff = β.dtCoeff)
    (hdx : α.dxCoeff = β.dxCoeff)
    (hdy : α.dyCoeff = β.dyCoeff) :
    α = β := by
  cases α
  cases β
  simp_all

/-- Coefficients of a real two-form in coordinates `(t,x,y)`, ordered as
`dt∧dx`, `dt∧dy`, `dx∧dy`. -/
structure RealThreeTwoForm where
  dt_dxCoeff : ℝ
  dt_dyCoeff : ℝ
  dx_dyCoeff : ℝ

@[ext]
theorem RealThreeTwoForm.ext {α β : RealThreeTwoForm}
    (hdt_dx : α.dt_dxCoeff = β.dt_dxCoeff)
    (hdt_dy : α.dt_dyCoeff = β.dt_dyCoeff)
    (hdx_dy : α.dx_dyCoeff = β.dx_dyCoeff) :
    α = β := by
  cases α
  cases β
  simp_all

/-- Coefficient of `dt∧dx∧dy` in the wedge of a one-form and a two-form.

If `α = a dt + b dx + c dy` and
`β = A dt∧dx + B dt∧dy + C dx∧dy`, then
`α∧β = (a C - b B + c A) dt∧dx∧dy`. -/
def RealThreeOneForm.wedgeTwoTopCoeff
    (α : RealThreeOneForm) (β : RealThreeTwoForm) : ℝ :=
  α.dtCoeff * β.dx_dyCoeff
    - α.dxCoeff * β.dt_dyCoeff
    + α.dyCoeff * β.dt_dxCoeff

/-- Scalar multiple of a real one-form. -/
def RealThreeOneForm.scale (a : ℝ) (α : RealThreeOneForm) :
    RealThreeOneForm :=
  { dtCoeff := a * α.dtCoeff
    dxCoeff := a * α.dxCoeff
    dyCoeff := a * α.dyCoeff }

/-- Scalar multiple of a real two-form. -/
def RealThreeTwoForm.scale (a : ℝ) (β : RealThreeTwoForm) :
    RealThreeTwoForm :=
  { dt_dxCoeff := a * β.dt_dxCoeff
    dt_dyCoeff := a * β.dt_dyCoeff
    dx_dyCoeff := a * β.dx_dyCoeff }

/-- Top coefficient of a wedge product scales by the product of scalar
weights. -/
theorem RealThreeOneForm.wedgeTwoTopCoeff_scale_scale
    (a b : ℝ) (α : RealThreeOneForm) (β : RealThreeTwoForm) :
    (α.scale a).wedgeTwoTopCoeff (β.scale b) =
      a * b * α.wedgeTwoTopCoeff β := by
  simp [RealThreeOneForm.scale, RealThreeTwoForm.scale,
    RealThreeOneForm.wedgeTwoTopCoeff]
  ring

/-- The standard finite Heisenberg contact form
`theta = dt + 2 (x dy - y dx)` at `zeta = x + i y`. -/
def standardFiniteHeisenbergContactForm
    (p : Complex × ℝ) : RealThreeOneForm :=
  { dtCoeff := 1
    dxCoeff := -2 * p.1.im
    dyCoeff := 2 * p.1.re }

/-- Finite Heisenberg left translation.

For `g=(a+ib,c)` and `p=(x+iy,t)`, this is
`(a+x + i(b+y), c+t+2(bx-ay))`, the convention preserving
`theta = dt + 2(x dy - y dx)`. -/
noncomputable def standardFiniteHeisenbergLeftTranslate
    (g p : Complex × ℝ) : Complex × ℝ :=
  (g.1 + p.1,
    g.2 + p.2 + 2 * (g.1.im * p.1.re - g.1.re * p.1.im))

/-- Pullback of the standard contact form by finite Heisenberg left
translation, written in the original `(t,x,y)` coordinates. -/
noncomputable def standardFiniteHeisenbergLeftTranslateContactPullback
    (g p : Complex × ℝ) : RealThreeOneForm :=
  { dtCoeff := 1
    dxCoeff :=
      2 * g.1.im +
        (standardFiniteHeisenbergContactForm
          (standardFiniteHeisenbergLeftTranslate g p)).dxCoeff
    dyCoeff :=
      -2 * g.1.re +
        (standardFiniteHeisenbergContactForm
          (standardFiniteHeisenbergLeftTranslate g p)).dyCoeff }

/-- Finite Heisenberg left translation preserves the standard contact form. -/
theorem standardFiniteHeisenbergContactForm_leftTranslate_pullback
    (g p : Complex × ℝ) :
    standardFiniteHeisenbergLeftTranslateContactPullback g p =
      standardFiniteHeisenbergContactForm p := by
  ext <;>
    simp [standardFiniteHeisenbergLeftTranslateContactPullback,
      standardFiniteHeisenbergContactForm,
      standardFiniteHeisenbergLeftTranslate] <;>
    ring

/-- The finite contact-volume density is invariant under Heisenberg left
translation. -/
theorem standardFiniteHeisenbergContactVolumeDensity_leftTranslate
    (g p : Complex × ℝ) :
    standardFiniteHeisenbergContactVolumeDensity
      (standardFiniteHeisenbergLeftTranslate g p) =
        standardFiniteHeisenbergContactVolumeDensity p := by
  rfl

/-- Finite Heisenberg rotation in the horizontal complex coordinate.

The parameters `c,s` are intended to satisfy `c^2+s^2=1`, so this is
`zeta ↦ (c+is) zeta` and `t ↦ t`. -/
noncomputable def standardFiniteHeisenbergRotate
    (c s : ℝ) (p : Complex × ℝ) : Complex × ℝ :=
  (({ re := c * p.1.re - s * p.1.im
      im := s * p.1.re + c * p.1.im } : Complex), p.2)

/-- Pullback of the standard contact form by a finite Heisenberg horizontal
rotation, written in the original `(t,x,y)` coordinates. -/
noncomputable def standardFiniteHeisenbergRotateContactPullback
    (c s : ℝ) (p : Complex × ℝ) : RealThreeOneForm :=
  let q := standardFiniteHeisenbergRotate c s p
  { dtCoeff := 1
    dxCoeff :=
      (standardFiniteHeisenbergContactForm q).dxCoeff * c +
        (standardFiniteHeisenbergContactForm q).dyCoeff * s
    dyCoeff :=
      (standardFiniteHeisenbergContactForm q).dxCoeff * (-s) +
        (standardFiniteHeisenbergContactForm q).dyCoeff * c }

/-- Unit horizontal rotations preserve the standard finite Heisenberg contact
form. -/
theorem standardFiniteHeisenbergContactForm_rotate_pullback
    {c s : ℝ} (hunit : c ^ 2 + s ^ 2 = 1) (p : Complex × ℝ) :
    standardFiniteHeisenbergRotateContactPullback c s p =
      standardFiniteHeisenbergContactForm p := by
  ext
  · simp [standardFiniteHeisenbergRotateContactPullback,
      standardFiniteHeisenbergContactForm,
      standardFiniteHeisenbergRotate]
  · simp [standardFiniteHeisenbergRotateContactPullback,
      standardFiniteHeisenbergContactForm,
      standardFiniteHeisenbergRotate]
    calc
      -(2 * (s * p.1.re + c * p.1.im) * c) +
          2 * (c * p.1.re - s * p.1.im) * s =
            -2 * p.1.im * (c ^ 2 + s ^ 2) := by ring
      _ = -(2 * p.1.im) := by rw [hunit]; ring
  · simp [standardFiniteHeisenbergRotateContactPullback,
      standardFiniteHeisenbergContactForm,
      standardFiniteHeisenbergRotate]
    calc
      2 * (s * p.1.re + c * p.1.im) * s +
          2 * (c * p.1.re - s * p.1.im) * c =
            2 * p.1.re * (c ^ 2 + s ^ 2) := by ring
      _ = 2 * p.1.re := by rw [hunit]; ring

/-- The finite contact-volume density is invariant under unit horizontal
rotations. -/
theorem standardFiniteHeisenbergContactVolumeDensity_rotate
    {c s : ℝ} (_hunit : c ^ 2 + s ^ 2 = 1) (p : Complex × ℝ) :
    standardFiniteHeisenbergContactVolumeDensity
      (standardFiniteHeisenbergRotate c s p) =
        standardFiniteHeisenbergContactVolumeDensity p := by
  rfl

/-- Finite Heisenberg dilation:
`(zeta,t) ↦ (r zeta, r^2 t)`. -/
noncomputable def standardFiniteHeisenbergDilation
    (r : ℝ) (p : Complex × ℝ) : Complex × ℝ :=
  (({ re := r * p.1.re
      im := r * p.1.im } : Complex), r ^ 2 * p.2)

/-- Pullback of the standard contact form by finite Heisenberg dilation,
written in the original `(t,x,y)` coordinates. -/
noncomputable def standardFiniteHeisenbergDilationContactPullback
    (r : ℝ) (p : Complex × ℝ) : RealThreeOneForm :=
  let q := standardFiniteHeisenbergDilation r p
  { dtCoeff := r ^ 2
    dxCoeff := (standardFiniteHeisenbergContactForm q).dxCoeff * r
    dyCoeff := (standardFiniteHeisenbergContactForm q).dyCoeff * r }

/-- Heisenberg dilation scales the standard contact form conformally:
`delta_r^* theta = r^2 theta`. -/
theorem standardFiniteHeisenbergContactForm_dilation_pullback
    (r : ℝ) (p : Complex × ℝ) :
    standardFiniteHeisenbergDilationContactPullback r p =
      (standardFiniteHeisenbergContactForm p).scale (r ^ 2) := by
  ext <;>
    simp [standardFiniteHeisenbergDilationContactPullback,
      standardFiniteHeisenbergContactForm,
      standardFiniteHeisenbergDilation, RealThreeOneForm.scale] <;>
    ring

/-- Exterior derivative of the standard finite Heisenberg contact form:
`d theta = 4 dx∧dy`. -/
def standardFiniteHeisenbergContactFormExteriorDerivative
    (_p : Complex × ℝ) : RealThreeTwoForm :=
  { dt_dxCoeff := 0
    dt_dyCoeff := 0
    dx_dyCoeff := 4 }

/-- Coordinate calculation for the finite Heisenberg contact volume:
`theta∧dtheta = 4 dt∧dx∧dy`. -/
theorem standardFiniteHeisenbergContactForm_wedge_dtheta_coeff
    (p : Complex × ℝ) :
    (standardFiniteHeisenbergContactForm p).wedgeTwoTopCoeff
      (standardFiniteHeisenbergContactFormExteriorDerivative p) = 4 := by
  simp [RealThreeOneForm.wedgeTwoTopCoeff,
    standardFiniteHeisenbergContactForm,
    standardFiniteHeisenbergContactFormExteriorDerivative]

/-- The finite contact-volume density is the contact-form wedge coefficient. -/
theorem standardFiniteHeisenbergContactVolumeDensity_eq_wedge_coeff
    (p : Complex × ℝ) :
    standardFiniteHeisenbergContactVolumeDensity p =
      (standardFiniteHeisenbergContactForm p).wedgeTwoTopCoeff
        (standardFiniteHeisenbergContactFormExteriorDerivative p) := by
  rw [standardFiniteHeisenbergContactForm_wedge_dtheta_coeff]
  rfl

/-- Pullback of `d theta` by finite Heisenberg dilation. -/
def standardFiniteHeisenbergDilationContactFormExteriorDerivativePullback
    (r : ℝ) (_p : Complex × ℝ) : RealThreeTwoForm :=
  { dt_dxCoeff := 0
    dt_dyCoeff := 0
    dx_dyCoeff := 4 * r ^ 2 }

/-- Heisenberg dilation scales `d theta` by the same conformal contact weight.
-/
theorem standardFiniteHeisenbergContactFormExteriorDerivative_dilation_pullback
    (r : ℝ) (p : Complex × ℝ) :
    standardFiniteHeisenbergDilationContactFormExteriorDerivativePullback r p =
      (standardFiniteHeisenbergContactFormExteriorDerivative p).scale
        (r ^ 2) := by
  ext <;>
    simp [standardFiniteHeisenbergDilationContactFormExteriorDerivativePullback,
      standardFiniteHeisenbergContactFormExteriorDerivative,
      RealThreeTwoForm.scale]
  ring

/-- Under Heisenberg dilation, the finite contact-volume top coefficient
scales by `r^4`. -/
theorem standardFiniteHeisenbergContactVolumeCoeff_dilation_pullback
    (r : ℝ) (p : Complex × ℝ) :
    (standardFiniteHeisenbergDilationContactPullback r p).wedgeTwoTopCoeff
      (standardFiniteHeisenbergDilationContactFormExteriorDerivativePullback
        r p) =
        r ^ 4 * standardFiniteHeisenbergContactVolumeDensity p := by
  rw [standardFiniteHeisenbergContactForm_dilation_pullback]
  rw [standardFiniteHeisenbergContactFormExteriorDerivative_dilation_pullback]
  rw [RealThreeOneForm.wedgeTwoTopCoeff_scale_scale]
  rw [← standardFiniteHeisenbergContactVolumeDensity_eq_wedge_coeff]
  ring

/-!
### Affine Heisenberg transformation algebra

The basic finite-chart maps used by the contact calculus obey the expected
group-type laws: left translations compose by the Heisenberg product, unit
horizontal rotations compose by angle addition, and dilations compose
multiplicatively.  These facts are independent of any application layer.
-/

/-- Identity element for the finite Heisenberg group law. -/
def standardFiniteHeisenbergIdentity : Complex × ℝ :=
  (0, 0)

/-- Inverse for the finite Heisenberg group law. -/
noncomputable def standardFiniteHeisenbergInverse
    (g : Complex × ℝ) : Complex × ℝ :=
  (-g.1, -g.2)

/-- Left translation by the identity is the identity map. -/
theorem standardFiniteHeisenbergLeftTranslate_identity_left
    (p : Complex × ℝ) :
    standardFiniteHeisenbergLeftTranslate standardFiniteHeisenbergIdentity p =
      p := by
  apply Prod.ext
  · simp [standardFiniteHeisenbergLeftTranslate,
      standardFiniteHeisenbergIdentity]
  · simp [standardFiniteHeisenbergLeftTranslate,
      standardFiniteHeisenbergIdentity]

/-- Finite Heisenberg left translations compose according to the Heisenberg
product. -/
theorem standardFiniteHeisenbergLeftTranslate_assoc
    (g h p : Complex × ℝ) :
    standardFiniteHeisenbergLeftTranslate g
        (standardFiniteHeisenbergLeftTranslate h p) =
      standardFiniteHeisenbergLeftTranslate
        (standardFiniteHeisenbergLeftTranslate g h) p := by
  apply Prod.ext
  · simp [standardFiniteHeisenbergLeftTranslate]
    abel
  · simp [standardFiniteHeisenbergLeftTranslate]
    ring

/-- The finite Heisenberg inverse is a left inverse for the group law. -/
theorem standardFiniteHeisenbergLeftTranslate_inverse_left
    (g : Complex × ℝ) :
    standardFiniteHeisenbergLeftTranslate
        (standardFiniteHeisenbergInverse g) g =
      standardFiniteHeisenbergIdentity := by
  apply Prod.ext
  · simp [standardFiniteHeisenbergLeftTranslate,
      standardFiniteHeisenbergInverse, standardFiniteHeisenbergIdentity]
  · simp [standardFiniteHeisenbergLeftTranslate,
      standardFiniteHeisenbergInverse, standardFiniteHeisenbergIdentity]
    ring

/-- The finite Heisenberg inverse is a right inverse for the group law. -/
theorem standardFiniteHeisenbergLeftTranslate_inverse_right
    (g : Complex × ℝ) :
    standardFiniteHeisenbergLeftTranslate g
        (standardFiniteHeisenbergInverse g) =
      standardFiniteHeisenbergIdentity := by
  apply Prod.ext
  · simp [standardFiniteHeisenbergLeftTranslate,
      standardFiniteHeisenbergInverse, standardFiniteHeisenbergIdentity]
  · simp [standardFiniteHeisenbergLeftTranslate,
      standardFiniteHeisenbergInverse, standardFiniteHeisenbergIdentity]
    ring

/-- Left translation by the inverse undoes left translation by `g`. -/
theorem standardFiniteHeisenbergLeftTranslate_inverse_apply_left
    (g p : Complex × ℝ) :
    standardFiniteHeisenbergLeftTranslate (standardFiniteHeisenbergInverse g)
        (standardFiniteHeisenbergLeftTranslate g p) =
      p := by
  rw [standardFiniteHeisenbergLeftTranslate_assoc,
    standardFiniteHeisenbergLeftTranslate_inverse_left,
    standardFiniteHeisenbergLeftTranslate_identity_left]

/-- Left translation by `g` undoes left translation by its inverse. -/
theorem standardFiniteHeisenbergLeftTranslate_inverse_apply_right
    (g p : Complex × ℝ) :
    standardFiniteHeisenbergLeftTranslate g
        (standardFiniteHeisenbergLeftTranslate
          (standardFiniteHeisenbergInverse g) p) =
      p := by
  rw [standardFiniteHeisenbergLeftTranslate_assoc,
    standardFiniteHeisenbergLeftTranslate_inverse_right,
    standardFiniteHeisenbergLeftTranslate_identity_left]

/-- The finite horizontal rotation with parameters `(1,0)` is the identity. -/
theorem standardFiniteHeisenbergRotate_identity
    (p : Complex × ℝ) :
    standardFiniteHeisenbergRotate 1 0 p = p := by
  apply Prod.ext
  · apply Complex.ext <;>
      simp [standardFiniteHeisenbergRotate]
  · simp [standardFiniteHeisenbergRotate]

/-- Finite horizontal rotations compose by the usual angle-addition law. -/
theorem standardFiniteHeisenbergRotate_comp
    (c₁ s₁ c₂ s₂ : ℝ) (p : Complex × ℝ) :
    standardFiniteHeisenbergRotate c₁ s₁
        (standardFiniteHeisenbergRotate c₂ s₂ p) =
      standardFiniteHeisenbergRotate
        (c₁ * c₂ - s₁ * s₂) (s₁ * c₂ + c₁ * s₂) p := by
  apply Prod.ext
  · apply Complex.ext <;>
      simp [standardFiniteHeisenbergRotate] <;>
      ring
  · simp [standardFiniteHeisenbergRotate]

/-- The angle-addition parameters of two unit horizontal rotations are again
unit. -/
theorem standardFiniteHeisenbergRotate_unit_comp
    {c₁ s₁ c₂ s₂ : ℝ}
    (h₁ : c₁ ^ 2 + s₁ ^ 2 = 1)
    (h₂ : c₂ ^ 2 + s₂ ^ 2 = 1) :
    (c₁ * c₂ - s₁ * s₂) ^ 2 +
        (s₁ * c₂ + c₁ * s₂) ^ 2 = 1 := by
  calc
    (c₁ * c₂ - s₁ * s₂) ^ 2 +
        (s₁ * c₂ + c₁ * s₂) ^ 2 =
      (c₁ ^ 2 + s₁ ^ 2) * (c₂ ^ 2 + s₂ ^ 2) := by
        ring
    _ = 1 := by
      rw [h₁, h₂]
      ring

/-- Dilation by scale `1` is the identity map. -/
theorem standardFiniteHeisenbergDilation_one
    (p : Complex × ℝ) :
    standardFiniteHeisenbergDilation 1 p = p := by
  apply Prod.ext
  · apply Complex.ext <;>
      simp [standardFiniteHeisenbergDilation]
  · simp [standardFiniteHeisenbergDilation]

/-- Finite Heisenberg dilations compose multiplicatively. -/
theorem standardFiniteHeisenbergDilation_comp
    (r s : ℝ) (p : Complex × ℝ) :
    standardFiniteHeisenbergDilation r
        (standardFiniteHeisenbergDilation s p) =
      standardFiniteHeisenbergDilation (r * s) p := by
  apply Prod.ext
  · apply Complex.ext <;>
      simp [standardFiniteHeisenbergDilation] <;>
      ring
  · simp [standardFiniteHeisenbergDilation]
    ring

/-- Unit horizontal rotations conjugate finite Heisenberg left translations by
rotating the translation parameter. -/
theorem standardFiniteHeisenbergRotate_leftTranslate_covariant
    {c s : ℝ} (hunit : c ^ 2 + s ^ 2 = 1)
    (g p : Complex × ℝ) :
    standardFiniteHeisenbergRotate c s
        (standardFiniteHeisenbergLeftTranslate g p) =
      standardFiniteHeisenbergLeftTranslate
        (standardFiniteHeisenbergRotate c s g)
        (standardFiniteHeisenbergRotate c s p) := by
  apply Prod.ext
  · apply Complex.ext <;>
      simp [standardFiniteHeisenbergRotate,
        standardFiniteHeisenbergLeftTranslate] <;>
      ring
  · simp [standardFiniteHeisenbergRotate,
      standardFiniteHeisenbergLeftTranslate]
    calc
      g.1.im * p.1.re - g.1.re * p.1.im =
        (c ^ 2 + s ^ 2) *
          (g.1.im * p.1.re - g.1.re * p.1.im) := by
            rw [hunit]
            ring
      _ =
        (s * g.1.re + c * g.1.im) *
            (c * p.1.re - s * p.1.im) -
          (c * g.1.re - s * g.1.im) *
            (s * p.1.re + c * p.1.im) := by
            ring

/-- Heisenberg dilations conjugate finite left translations by dilating the
translation parameter. -/
theorem standardFiniteHeisenbergDilation_leftTranslate_covariant
    (r : ℝ) (g p : Complex × ℝ) :
    standardFiniteHeisenbergDilation r
        (standardFiniteHeisenbergLeftTranslate g p) =
      standardFiniteHeisenbergLeftTranslate
        (standardFiniteHeisenbergDilation r g)
        (standardFiniteHeisenbergDilation r p) := by
  apply Prod.ext
  · apply Complex.ext <;>
      simp [standardFiniteHeisenbergDilation,
        standardFiniteHeisenbergLeftTranslate] <;>
      ring
  · simp [standardFiniteHeisenbergDilation,
      standardFiniteHeisenbergLeftTranslate]
    ring

/-- Horizontal rotations and Heisenberg dilations commute on the finite
chart. -/
theorem standardFiniteHeisenbergRotate_dilation_commute
    (c s r : ℝ) (p : Complex × ℝ) :
    standardFiniteHeisenbergRotate c s
        (standardFiniteHeisenbergDilation r p) =
      standardFiniteHeisenbergDilation r
        (standardFiniteHeisenbergRotate c s p) := by
  apply Prod.ext
  · apply Complex.ext <;>
      simp [standardFiniteHeisenbergRotate,
        standardFiniteHeisenbergDilation] <;>
      ring
  · simp [standardFiniteHeisenbergRotate,
      standardFiniteHeisenbergDilation]

/-- Standard finite-chart Heisenberg similarity: translate after rotating and
dilating the horizontal Heisenberg coordinates. -/
noncomputable def standardFiniteHeisenbergSimilarity
    (g : Complex × ℝ) (c s r : ℝ) (p : Complex × ℝ) : Complex × ℝ :=
  standardFiniteHeisenbergLeftTranslate g
    (standardFiniteHeisenbergRotate c s
      (standardFiniteHeisenbergDilation r p))

/-- Finite Heisenberg similarities are closed under composition.  The second
translation parameter is first dilated and rotated by the linear part of the
first similarity, then multiplied into the first translation parameter. -/
theorem standardFiniteHeisenbergSimilarity_comp
    {c₁ s₁ : ℝ} (hunit₁ : c₁ ^ 2 + s₁ ^ 2 = 1)
    (g₁ g₂ : Complex × ℝ) (c₂ s₂ r₁ r₂ : ℝ) (p : Complex × ℝ) :
    standardFiniteHeisenbergSimilarity g₁ c₁ s₁ r₁
        (standardFiniteHeisenbergSimilarity g₂ c₂ s₂ r₂ p) =
      standardFiniteHeisenbergSimilarity
        (standardFiniteHeisenbergLeftTranslate g₁
          (standardFiniteHeisenbergRotate c₁ s₁
            (standardFiniteHeisenbergDilation r₁ g₂)))
        (c₁ * c₂ - s₁ * s₂) (s₁ * c₂ + c₁ * s₂) (r₁ * r₂) p := by
  unfold standardFiniteHeisenbergSimilarity
  rw [standardFiniteHeisenbergDilation_leftTranslate_covariant]
  rw [standardFiniteHeisenbergRotate_leftTranslate_covariant hunit₁]
  rw [standardFiniteHeisenbergLeftTranslate_assoc]
  rw [← standardFiniteHeisenbergRotate_dilation_commute c₂ s₂ r₁]
  rw [standardFiniteHeisenbergDilation_comp]
  rw [standardFiniteHeisenbergRotate_comp]

/-!
### Boundary kernel covariance for affine Heisenberg similarities

The finite boundary pair kernel induced by the Siegel Hermitian form is
preserved by Heisenberg translations and unit horizontal rotations, while
dilations scale it by the contact weight.  Thus a finite Heisenberg
similarity scales the kernel by `r^2`.
-/

/-- Finite Heisenberg left translations preserve the boundary pair kernel. -/
theorem standardFiniteHeisenbergPairKernel_leftTranslate
    (g p q : Complex × ℝ) :
    standardFiniteHeisenbergPairKernel
        (standardFiniteHeisenbergLeftTranslate g p)
        (standardFiniteHeisenbergLeftTranslate g q) =
      standardFiniteHeisenbergPairKernel p q := by
  apply Complex.ext <;>
    simp [standardFiniteHeisenbergPairKernel,
      standardFiniteHeisenbergLeftTranslate, Complex.normSq,
      Complex.mul_re, Complex.mul_im] <;>
    ring

/-- Unit horizontal rotations preserve the boundary pair kernel. -/
theorem standardFiniteHeisenbergPairKernel_rotate
    {c s : ℝ} (hunit : c ^ 2 + s ^ 2 = 1)
    (p q : Complex × ℝ) :
    standardFiniteHeisenbergPairKernel
        (standardFiniteHeisenbergRotate c s p)
        (standardFiniteHeisenbergRotate c s q) =
      standardFiniteHeisenbergPairKernel p q := by
  have hs : s ^ 2 = 1 - c ^ 2 := by nlinarith
  apply Complex.ext <;>
    simp [standardFiniteHeisenbergPairKernel,
      standardFiniteHeisenbergRotate, Complex.normSq,
      Complex.mul_re, Complex.mul_im] <;>
    ring_nf <;>
    rw [hs] <;>
    ring

/-- Heisenberg dilations scale the boundary pair kernel by `r^2`. -/
theorem standardFiniteHeisenbergPairKernel_dilation
    (r : ℝ) (p q : Complex × ℝ) :
    standardFiniteHeisenbergPairKernel
        (standardFiniteHeisenbergDilation r p)
        (standardFiniteHeisenbergDilation r q) =
      (r ^ 2 : ℂ) * standardFiniteHeisenbergPairKernel p q := by
  apply Complex.ext <;>
    simp [standardFiniteHeisenbergPairKernel,
      standardFiniteHeisenbergDilation, Complex.normSq,
      Complex.mul_re, Complex.mul_im, ← Complex.ofReal_pow] <;>
    ring

/-- A finite Heisenberg similarity scales the boundary pair kernel by the
square of its dilation parameter. -/
theorem standardFiniteHeisenbergPairKernel_similarity
    {c s : ℝ} (hunit : c ^ 2 + s ^ 2 = 1)
    (g : Complex × ℝ) (r : ℝ) (p q : Complex × ℝ) :
    standardFiniteHeisenbergPairKernel
        (standardFiniteHeisenbergSimilarity g c s r p)
        (standardFiniteHeisenbergSimilarity g c s r q) =
      (r ^ 2 : ℂ) * standardFiniteHeisenbergPairKernel p q := by
  unfold standardFiniteHeisenbergSimilarity
  rw [standardFiniteHeisenbergPairKernel_leftTranslate]
  rw [standardFiniteHeisenbergPairKernel_rotate hunit]
  rw [standardFiniteHeisenbergPairKernel_dilation]

/-- Nondegenerate finite Heisenberg similarities preserve finite boundary
cross-ratios. -/
theorem standardHeisenbergBoundaryCrossRatio_finite_similarity
    {c s : ℝ} (hunit : c ^ 2 + s ^ 2 = 1)
    (g : Complex × ℝ) (r : ℝ) (hr : r ≠ 0)
    (a b p d : Complex × ℝ) :
    standardHeisenbergBoundaryCrossRatio
        (some (standardFiniteHeisenbergSimilarity g c s r a))
        (some (standardFiniteHeisenbergSimilarity g c s r b))
        (some (standardFiniteHeisenbergSimilarity g c s r p))
        (some (standardFiniteHeisenbergSimilarity g c s r d)) =
      standardHeisenbergBoundaryCrossRatio
        (some a) (some b) (some p) (some d) := by
  let scale : Complex := (r ^ 2 : ℂ)
  have hscale : scale ≠ 0 := by
    simpa [scale] using Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hr)
  rw [standardHeisenbergBoundaryCrossRatio,
    standardHeisenbergBoundaryCrossRatio]
  rw [standardHeisenbergPairing_finiteKernel]
  rw [standardHeisenbergPairing_finiteKernel]
  rw [standardHeisenbergPairing_finiteKernel]
  rw [standardHeisenbergPairing_finiteKernel]
  rw [standardHeisenbergPairing_finiteKernel]
  rw [standardHeisenbergPairing_finiteKernel]
  rw [standardHeisenbergPairing_finiteKernel]
  rw [standardHeisenbergPairing_finiteKernel]
  rw [standardFiniteHeisenbergPairKernel_similarity hunit g r p a]
  rw [standardFiniteHeisenbergPairKernel_similarity hunit g r d b]
  rw [standardFiniteHeisenbergPairKernel_similarity hunit g r d a]
  rw [standardFiniteHeisenbergPairKernel_similarity hunit g r p b]
  change
    (scale * standardFiniteHeisenbergPairKernel p a *
        (scale * standardFiniteHeisenbergPairKernel d b)) /
      (scale * standardFiniteHeisenbergPairKernel d a *
        (scale * standardFiniteHeisenbergPairKernel p b)) =
    standardFiniteHeisenbergPairKernel p a *
        standardFiniteHeisenbergPairKernel d b /
      (standardFiniteHeisenbergPairKernel d a *
        standardFiniteHeisenbergPairKernel p b)
  field_simp [hscale]

/-- Finite Heisenberg similarities rescale finite boundary triple products by
the cube of the dilation contact weight. -/
theorem standardHeisenbergBoundaryTripleProduct_finite_similarity
    {c s : ℝ} (hunit : c ^ 2 + s ^ 2 = 1)
    (g : Complex × ℝ) (r : ℝ) (a b p : Complex × ℝ) :
    standardHeisenbergBoundaryTripleProduct
        (some (standardFiniteHeisenbergSimilarity g c s r a))
        (some (standardFiniteHeisenbergSimilarity g c s r b))
        (some (standardFiniteHeisenbergSimilarity g c s r p)) =
      ((r ^ 2 : ℂ) ^ 3) *
        standardHeisenbergBoundaryTripleProduct (some a) (some b) (some p) := by
  let scale : Complex := (r ^ 2 : ℂ)
  rw [standardHeisenbergBoundaryTripleProduct,
    standardHeisenbergBoundaryTripleProduct]
  rw [standardHeisenbergPairing_finiteKernel]
  rw [standardHeisenbergPairing_finiteKernel]
  rw [standardHeisenbergPairing_finiteKernel]
  rw [standardHeisenbergPairing_finiteKernel]
  rw [standardHeisenbergPairing_finiteKernel]
  rw [standardHeisenbergPairing_finiteKernel]
  rw [standardFiniteHeisenbergPairKernel_similarity hunit g r a b]
  rw [standardFiniteHeisenbergPairKernel_similarity hunit g r b p]
  rw [standardFiniteHeisenbergPairKernel_similarity hunit g r p a]
  change
    -(scale * standardFiniteHeisenbergPairKernel a b *
      (scale * standardFiniteHeisenbergPairKernel b p) *
      (scale * standardFiniteHeisenbergPairKernel p a)) =
    scale ^ 3 *
      -(standardFiniteHeisenbergPairKernel a b *
        standardFiniteHeisenbergPairKernel b p *
        standardFiniteHeisenbergPairKernel p a)
  ring

/-- Finite Heisenberg similarities fixing infinity preserve the
first-infinity boundary cross-ratio reduction whenever the dilation scale is
nonzero. -/
theorem standardHeisenbergBoundaryCrossRatio_infinity_first_similarity
    {c s : ℝ} (hunit : c ^ 2 + s ^ 2 = 1)
    (g : Complex × ℝ) (r : ℝ) (hr : r ≠ 0)
    (b p d : Complex × ℝ) :
    standardHeisenbergBoundaryCrossRatio
        none
        (some (standardFiniteHeisenbergSimilarity g c s r b))
        (some (standardFiniteHeisenbergSimilarity g c s r p))
        (some (standardFiniteHeisenbergSimilarity g c s r d)) =
      standardHeisenbergBoundaryCrossRatio none (some b) (some p) (some d) := by
  let scale : Complex := (r ^ 2 : ℂ)
  have hscale : scale ≠ 0 := by
    simpa [scale] using Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hr)
  rw [standardHeisenbergBoundaryCrossRatio_infinity_first_finiteKernel]
  rw [standardHeisenbergBoundaryCrossRatio_infinity_first_finiteKernel]
  rw [standardFiniteHeisenbergPairKernel_similarity hunit g r d b]
  rw [standardFiniteHeisenbergPairKernel_similarity hunit g r p b]
  change
    scale * standardFiniteHeisenbergPairKernel d b /
        (scale * standardFiniteHeisenbergPairKernel p b) =
      standardFiniteHeisenbergPairKernel d b /
        standardFiniteHeisenbergPairKernel p b
  field_simp [hscale]

/-- Finite Heisenberg similarities fixing infinity scale the
first-infinity boundary triple-product reduction by the dilation contact
weight. -/
theorem standardHeisenbergBoundaryTripleProduct_infinity_left_similarity
    {c s : ℝ} (hunit : c ^ 2 + s ^ 2 = 1)
    (g : Complex × ℝ) (r : ℝ) (p q : Complex × ℝ) :
    standardHeisenbergBoundaryTripleProduct
        none
        (some (standardFiniteHeisenbergSimilarity g c s r p))
        (some (standardFiniteHeisenbergSimilarity g c s r q)) =
      (r ^ 2 : ℂ) *
        standardHeisenbergBoundaryTripleProduct none (some p) (some q) := by
  rw [standardHeisenbergBoundaryTripleProduct_infinity_left_finiteKernel]
  rw [standardHeisenbergBoundaryTripleProduct_infinity_left_finiteKernel]
  rw [standardFiniteHeisenbergPairKernel_similarity hunit g r p q]
  ring

/-!
### Finite-chart contact-conformal package

The following structure packages the finite-chart contact transformation law
independently of any application layer.  The weight is constant for the three
basic transformations formalized here: translations, rotations, and dilations.
-/

/-- A finite Heisenberg chart map with a constant contact-conformal weight.

The fields record the pullback of `theta` and `dtheta` in the source
coordinates.  This deliberately stays chartwise; compactification and inversion
belong to later overlap work. -/
structure FiniteHeisenbergContactConformalMap where
  pointMap : Complex × ℝ -> Complex × ℝ
  weight : ℝ
  contactPullback : Complex × ℝ -> RealThreeOneForm
  dContactPullback : Complex × ℝ -> RealThreeTwoForm
  contactPullback_eq :
    ∀ p, contactPullback p =
      (standardFiniteHeisenbergContactForm p).scale weight
  dContactPullback_eq :
    ∀ p, dContactPullback p =
      (standardFiniteHeisenbergContactFormExteriorDerivative p).scale weight

namespace FiniteHeisenbergContactConformalMap

/-- Top contact-volume coefficient of the recorded pullback forms. -/
def pullbackTopCoeff
    (F : FiniteHeisenbergContactConformalMap) (p : Complex × ℝ) : ℝ :=
  (F.contactPullback p).wedgeTwoTopCoeff (F.dContactPullback p)

/-- A contact-conformal finite-chart map scales the top contact coefficient by
the square of its contact weight. -/
theorem pullbackTopCoeff_eq_weight_sq_density
    (F : FiniteHeisenbergContactConformalMap) (p : Complex × ℝ) :
    F.pullbackTopCoeff p =
      F.weight ^ 2 * standardFiniteHeisenbergContactVolumeDensity p := by
  unfold pullbackTopCoeff
  rw [F.contactPullback_eq p, F.dContactPullback_eq p]
  rw [RealThreeOneForm.wedgeTwoTopCoeff_scale_scale]
  rw [← standardFiniteHeisenbergContactVolumeDensity_eq_wedge_coeff]
  ring

/-- Formal composition of two constant-weight contact-conformal chart laws.

The pullback fields record the product-weight law directly.  Analytic chain
rules for larger chart overlaps are deliberately outside this small package. -/
def formalComposite
    (F G : FiniteHeisenbergContactConformalMap) :
    FiniteHeisenbergContactConformalMap where
  pointMap := fun p => F.pointMap (G.pointMap p)
  weight := F.weight * G.weight
  contactPullback := fun p =>
    (standardFiniteHeisenbergContactForm p).scale (F.weight * G.weight)
  dContactPullback := fun p =>
    (standardFiniteHeisenbergContactFormExteriorDerivative p).scale
      (F.weight * G.weight)
  contactPullback_eq := by
    intro p
    rfl
  dContactPullback_eq := by
    intro p
    rfl

@[simp]
theorem formalComposite_weight
    (F G : FiniteHeisenbergContactConformalMap) :
    (F.formalComposite G).weight = F.weight * G.weight :=
  rfl

end FiniteHeisenbergContactConformalMap

/-!
### Partial and pointwise contact-conformal chart transitions

Inversions and second-chart overlaps do not behave like the affine
Heisenberg maps above: they are naturally partial in a finite chart and their
contact scale can vary with the point.  The next structure records exactly the
local contact-conformal law needed for such overlaps, without committing to a
closed-form inversion formula.
-/

/-- A partial finite Heisenberg chart map with pointwise contact-conformal
weight.

The domain allows chart transitions that omit a pole, as inversion does. -/
structure PartialFiniteHeisenbergContactConformalMap where
  domain : Complex × ℝ -> Prop
  pointMap : (p : Complex × ℝ) -> domain p -> Complex × ℝ
  weight : (p : Complex × ℝ) -> domain p -> ℝ
  contactPullback : (p : Complex × ℝ) -> domain p -> RealThreeOneForm
  dContactPullback : (p : Complex × ℝ) -> domain p -> RealThreeTwoForm
  contactPullback_eq :
    ∀ p hp, contactPullback p hp =
      (standardFiniteHeisenbergContactForm p).scale (weight p hp)
  pullbackTopCoeff_eq :
    ∀ p hp,
      (contactPullback p hp).wedgeTwoTopCoeff (dContactPullback p hp) =
        (weight p hp) ^ 2 * standardFiniteHeisenbergContactVolumeDensity p

namespace PartialFiniteHeisenbergContactConformalMap

/-- Top contact-volume coefficient of a pointwise contact-conformal pullback.
-/
def pullbackTopCoeff
    (F : PartialFiniteHeisenbergContactConformalMap)
    (p : Complex × ℝ) (hp : F.domain p) : ℝ :=
  (F.contactPullback p hp).wedgeTwoTopCoeff (F.dContactPullback p hp)

/-- A pointwise contact-conformal finite-chart map scales the top coefficient
by the square of its pointwise contact weight. -/
theorem pullbackTopCoeff_eq_weight_sq_density
    (F : PartialFiniteHeisenbergContactConformalMap)
    (p : Complex × ℝ) (hp : F.domain p) :
    F.pullbackTopCoeff p hp =
      (F.weight p hp) ^ 2 * standardFiniteHeisenbergContactVolumeDensity p := by
  unfold pullbackTopCoeff
  exact F.pullbackTopCoeff_eq p hp

end PartialFiniteHeisenbergContactConformalMap

namespace FiniteHeisenbergContactConformalMap

/-- A constant-weight finite contact-conformal map is a special case of the
partial pointwise package, with full finite-chart domain. -/
def toPartial (F : FiniteHeisenbergContactConformalMap) :
    PartialFiniteHeisenbergContactConformalMap where
  domain := fun _ => True
  pointMap := fun p _ => F.pointMap p
  weight := fun _ _ => F.weight
  contactPullback := fun p _ => F.contactPullback p
  dContactPullback := fun p _ => F.dContactPullback p
  contactPullback_eq := by
    intro p _
    exact F.contactPullback_eq p
  pullbackTopCoeff_eq := by
    intro p _
    exact F.pullbackTopCoeff_eq_weight_sq_density p

@[simp]
theorem toPartial_weight
    (F : FiniteHeisenbergContactConformalMap)
    (p : Complex × ℝ) (hp : F.toPartial.domain p) :
    F.toPartial.weight p hp = F.weight :=
  rfl

end FiniteHeisenbergContactConformalMap

/-- Contact-conformal package for finite Heisenberg left translation. -/
noncomputable def standardFiniteHeisenbergLeftTranslateContactConformalMap
    (g : Complex × ℝ) :
    FiniteHeisenbergContactConformalMap where
  pointMap := standardFiniteHeisenbergLeftTranslate g
  weight := 1
  contactPullback := standardFiniteHeisenbergLeftTranslateContactPullback g
  dContactPullback := standardFiniteHeisenbergContactFormExteriorDerivative
  contactPullback_eq := by
    intro p
    rw [standardFiniteHeisenbergContactForm_leftTranslate_pullback]
    ext <;> simp [RealThreeOneForm.scale]
  dContactPullback_eq := by
    intro p
    ext <;> simp [RealThreeTwoForm.scale]

/-- Contact-conformal package for unit horizontal rotations. -/
noncomputable def standardFiniteHeisenbergRotateContactConformalMap
    {c s : ℝ} (hunit : c ^ 2 + s ^ 2 = 1) :
    FiniteHeisenbergContactConformalMap where
  pointMap := standardFiniteHeisenbergRotate c s
  weight := 1
  contactPullback := standardFiniteHeisenbergRotateContactPullback c s
  dContactPullback := standardFiniteHeisenbergContactFormExteriorDerivative
  contactPullback_eq := by
    intro p
    rw [standardFiniteHeisenbergContactForm_rotate_pullback hunit]
    ext <;> simp [RealThreeOneForm.scale]
  dContactPullback_eq := by
    intro p
    ext <;> simp [RealThreeTwoForm.scale]

/-- Contact-conformal package for Heisenberg dilation. -/
noncomputable def standardFiniteHeisenbergDilationContactConformalMap
    (r : ℝ) :
    FiniteHeisenbergContactConformalMap where
  pointMap := standardFiniteHeisenbergDilation r
  weight := r ^ 2
  contactPullback := standardFiniteHeisenbergDilationContactPullback r
  dContactPullback :=
    standardFiniteHeisenbergDilationContactFormExteriorDerivativePullback r
  contactPullback_eq :=
    standardFiniteHeisenbergContactForm_dilation_pullback r
  dContactPullback_eq :=
    standardFiniteHeisenbergContactFormExteriorDerivative_dilation_pullback r

/-- Contact-conformal package for finite Heisenberg similarities generated by
a left translation, a unit horizontal rotation, and a dilation. -/
noncomputable def standardFiniteHeisenbergSimilarityContactConformalMap
    {c s : ℝ} (hunit : c ^ 2 + s ^ 2 = 1)
    (g : Complex × ℝ) (r : ℝ) :
    FiniteHeisenbergContactConformalMap :=
  (standardFiniteHeisenbergLeftTranslateContactConformalMap g).formalComposite
    ((standardFiniteHeisenbergRotateContactConformalMap hunit).formalComposite
      (standardFiniteHeisenbergDilationContactConformalMap r))

theorem standardFiniteHeisenbergSimilarityContactConformalMap_pointMap
    {c s : ℝ} (hunit : c ^ 2 + s ^ 2 = 1)
    (g : Complex × ℝ) (r : ℝ) (p : Complex × ℝ) :
    (standardFiniteHeisenbergSimilarityContactConformalMap hunit g r).pointMap p =
      standardFiniteHeisenbergSimilarity g c s r p :=
  rfl

theorem standardFiniteHeisenbergSimilarityContactConformalMap_weight
    {c s : ℝ} (hunit : c ^ 2 + s ^ 2 = 1)
    (g : Complex × ℝ) (r : ℝ) :
    (standardFiniteHeisenbergSimilarityContactConformalMap hunit g r).weight =
      r ^ 2 := by
  simp [standardFiniteHeisenbergSimilarityContactConformalMap,
    FiniteHeisenbergContactConformalMap.formalComposite,
    standardFiniteHeisenbergLeftTranslateContactConformalMap,
    standardFiniteHeisenbergRotateContactConformalMap,
    standardFiniteHeisenbergDilationContactConformalMap]

/-- A finite Heisenberg similarity scales the contact-volume top coefficient
by `r^4`, since its contact weight is `r^2`. -/
theorem standardFiniteHeisenbergSimilarity_pullbackTopCoeff
    {c s : ℝ} (hunit : c ^ 2 + s ^ 2 = 1)
    (g : Complex × ℝ) (r : ℝ) (p : Complex × ℝ) :
    (standardFiniteHeisenbergSimilarityContactConformalMap hunit g r
      ).pullbackTopCoeff p =
      r ^ 4 * standardFiniteHeisenbergContactVolumeDensity p := by
  rw [FiniteHeisenbergContactConformalMap.pullbackTopCoeff_eq_weight_sq_density]
  rw [standardFiniteHeisenbergSimilarityContactConformalMap_weight hunit g r]
  ring

/-!
### Compactified contact-conformal maps fixing infinity

The finite-chart affine maps above extend to the one-point compactification by
fixing infinity.  This is not yet the full compactified CR automorphism group:
inversion needs a second chart.  It is enough to record the checked overlap
laws for the affine Heisenberg chart and their behavior at the compactified
point.
-/

/-- A compactified Heisenberg boundary map whose finite-chart restriction is a
constant-weight contact-conformal map and which fixes infinity. -/
structure CompactifiedHeisenbergContactConformalMap where
  finitePart : FiniteHeisenbergContactConformalMap
  boundaryMap : HeisenbergBoundaryPoint -> HeisenbergBoundaryPoint
  boundaryMap_finite :
    ∀ p, boundaryMap (some p) = some (finitePart.pointMap p)
  boundaryMap_infinity :
    boundaryMap none = none

namespace CompactifiedHeisenbergContactConformalMap

/-- The contact weight of a compactified affine chart map. -/
def weight (F : CompactifiedHeisenbergContactConformalMap) : ℝ :=
  F.finitePart.weight

/-- Finite pullback top coefficient scales by the square of the contact
weight. -/
theorem finitePullbackTopCoeff_eq_weight_sq_density
    (F : CompactifiedHeisenbergContactConformalMap) (p : Complex × ℝ) :
    F.finitePart.pullbackTopCoeff p =
      F.weight ^ 2 * standardFiniteHeisenbergContactVolumeDensity p := by
  exact F.finitePart.pullbackTopCoeff_eq_weight_sq_density p

/-- Composition of compactified affine contact-conformal maps fixing infinity.

The finite part uses the finite-chart formal composite, while the boundary map
is the actual composition of the two compactified boundary maps. -/
def formalComposite
    (F G : CompactifiedHeisenbergContactConformalMap) :
    CompactifiedHeisenbergContactConformalMap where
  finitePart := F.finitePart.formalComposite G.finitePart
  boundaryMap := fun P => F.boundaryMap (G.boundaryMap P)
  boundaryMap_finite := by
    intro p
    rw [G.boundaryMap_finite p]
    rw [F.boundaryMap_finite (G.finitePart.pointMap p)]
    rfl
  boundaryMap_infinity := by
    rw [G.boundaryMap_infinity, F.boundaryMap_infinity]

@[simp]
theorem formalComposite_weight
    (F G : CompactifiedHeisenbergContactConformalMap) :
    (F.formalComposite G).weight = F.weight * G.weight :=
  rfl

@[simp]
theorem formalComposite_boundaryMap
    (F G : CompactifiedHeisenbergContactConformalMap)
    (P : HeisenbergBoundaryPoint) :
    (F.formalComposite G).boundaryMap P = F.boundaryMap (G.boundaryMap P) :=
  rfl

theorem formalComposite_finite
    (F G : CompactifiedHeisenbergContactConformalMap) (p : Complex × ℝ) :
    (F.formalComposite G).boundaryMap (some p) =
      some ((F.finitePart.formalComposite G.finitePart).pointMap p) :=
  (F.formalComposite G).boundaryMap_finite p

theorem formalComposite_infinity
    (F G : CompactifiedHeisenbergContactConformalMap) :
    (F.formalComposite G).boundaryMap none = none :=
  (F.formalComposite G).boundaryMap_infinity

end CompactifiedHeisenbergContactConformalMap

/-- Compactified left translation fixes infinity and is contact-conformal on
the finite chart. -/
noncomputable def standardHeisenbergLeftTranslateCompactifiedContactMap
    (g : Complex × ℝ) :
    CompactifiedHeisenbergContactConformalMap where
  finitePart := standardFiniteHeisenbergLeftTranslateContactConformalMap g
  boundaryMap
    | none => none
    | some p => some (standardFiniteHeisenbergLeftTranslate g p)
  boundaryMap_finite := by
    intro p
    rfl
  boundaryMap_infinity := rfl

/-- Compactified unit horizontal rotation fixes infinity and is
contact-conformal on the finite chart. -/
noncomputable def standardHeisenbergRotateCompactifiedContactMap
    {c s : ℝ} (hunit : c ^ 2 + s ^ 2 = 1) :
    CompactifiedHeisenbergContactConformalMap where
  finitePart := standardFiniteHeisenbergRotateContactConformalMap hunit
  boundaryMap
    | none => none
    | some p => some (standardFiniteHeisenbergRotate c s p)
  boundaryMap_finite := by
    intro p
    rfl
  boundaryMap_infinity := rfl

/-- Compactified Heisenberg dilation fixes infinity and is contact-conformal
on the finite chart. -/
noncomputable def standardHeisenbergDilationCompactifiedContactMap
    (r : ℝ) :
    CompactifiedHeisenbergContactConformalMap where
  finitePart := standardFiniteHeisenbergDilationContactConformalMap r
  boundaryMap
    | none => none
    | some p => some (standardFiniteHeisenbergDilation r p)
  boundaryMap_finite := by
    intro p
    rfl
  boundaryMap_infinity := rfl

/-- Compactified finite Heisenberg similarity fixes infinity and is
contact-conformal on the finite chart. -/
noncomputable def standardHeisenbergSimilarityCompactifiedContactMap
    {c s : ℝ} (hunit : c ^ 2 + s ^ 2 = 1)
    (g : Complex × ℝ) (r : ℝ) :
    CompactifiedHeisenbergContactConformalMap where
  finitePart := standardFiniteHeisenbergSimilarityContactConformalMap hunit g r
  boundaryMap
    | none => none
    | some p => some (standardFiniteHeisenbergSimilarity g c s r p)
  boundaryMap_finite := by
    intro p
    rfl
  boundaryMap_infinity := rfl

theorem standardHeisenbergSimilarityCompactifiedContactMap_weight
    {c s : ℝ} (hunit : c ^ 2 + s ^ 2 = 1)
    (g : Complex × ℝ) (r : ℝ) :
    (standardHeisenbergSimilarityCompactifiedContactMap hunit g r).weight =
      r ^ 2 :=
  standardFiniteHeisenbergSimilarityContactConformalMap_weight hunit g r

theorem standardHeisenbergSimilarityCompactifiedContactMap_finite
    {c s : ℝ} (hunit : c ^ 2 + s ^ 2 = 1)
    (g : Complex × ℝ) (r : ℝ) (p : Complex × ℝ) :
    (standardHeisenbergSimilarityCompactifiedContactMap hunit g r).boundaryMap
        (some p) =
      some (standardFiniteHeisenbergSimilarity g c s r p) :=
  rfl

theorem standardHeisenbergSimilarityCompactifiedContactMap_infinity
    {c s : ℝ} (hunit : c ^ 2 + s ^ 2 = 1)
    (g : Complex × ℝ) (r : ℝ) :
    (standardHeisenbergSimilarityCompactifiedContactMap hunit g r).boundaryMap
        none = none :=
  rfl

theorem standardHeisenbergSimilarityCompactifiedPullbackTopCoeff
    {c s : ℝ} (hunit : c ^ 2 + s ^ 2 = 1)
    (g : Complex × ℝ) (r : ℝ) (p : Complex × ℝ) :
    ((standardHeisenbergSimilarityCompactifiedContactMap hunit g r).finitePart
        ).pullbackTopCoeff p =
      r ^ 4 * standardFiniteHeisenbergContactVolumeDensity p :=
  standardFiniteHeisenbergSimilarity_pullbackTopCoeff hunit g r p

/-- Compactified Heisenberg similarities obey the same boundary composition
law as their finite-chart restrictions, while fixing infinity. -/
theorem standardHeisenbergSimilarityCompactifiedContactMap_comp_boundaryMap
    {c₁ s₁ c₂ s₂ : ℝ}
    (h₁ : c₁ ^ 2 + s₁ ^ 2 = 1)
    (h₂ : c₂ ^ 2 + s₂ ^ 2 = 1)
    (g₁ g₂ : Complex × ℝ) (r₁ r₂ : ℝ)
    (P : HeisenbergBoundaryPoint) :
    (standardHeisenbergSimilarityCompactifiedContactMap h₁ g₁ r₁).boundaryMap
        ((standardHeisenbergSimilarityCompactifiedContactMap h₂ g₂ r₂
          ).boundaryMap P) =
      (standardHeisenbergSimilarityCompactifiedContactMap
        (standardFiniteHeisenbergRotate_unit_comp h₁ h₂)
        (standardFiniteHeisenbergLeftTranslate g₁
          (standardFiniteHeisenbergRotate c₁ s₁
            (standardFiniteHeisenbergDilation r₁ g₂)))
        (r₁ * r₂)).boundaryMap P := by
  cases P with
  | none => rfl
  | some p =>
      simp [standardHeisenbergSimilarityCompactifiedContactMap,
        standardFiniteHeisenbergSimilarity_comp h₁]

/-- The formal contact weight of the compactified composite of two
similarities is the square of the composed dilation scale. -/
theorem standardHeisenbergSimilarityCompactifiedContactMap_formalComposite_weight
    {c₁ s₁ c₂ s₂ : ℝ}
    (h₁ : c₁ ^ 2 + s₁ ^ 2 = 1)
    (h₂ : c₂ ^ 2 + s₂ ^ 2 = 1)
    (g₁ g₂ : Complex × ℝ) (r₁ r₂ : ℝ) :
    ((standardHeisenbergSimilarityCompactifiedContactMap h₁ g₁ r₁
        ).formalComposite
        (standardHeisenbergSimilarityCompactifiedContactMap h₂ g₂ r₂
        )).weight =
      (r₁ * r₂) ^ 2 := by
  rw [CompactifiedHeisenbergContactConformalMap.formalComposite_weight]
  rw [standardHeisenbergSimilarityCompactifiedContactMap_weight h₁ g₁ r₁]
  rw [standardHeisenbergSimilarityCompactifiedContactMap_weight h₂ g₂ r₂]
  ring

/-- The compactified formal-composite contact weight agrees with the
contact weight of the similarity produced by the finite-chart group law. -/
theorem standardHeisenbergSimilarityCompactifiedContactMap_formalComposite_weight_eq_comp
    {c₁ s₁ c₂ s₂ : ℝ}
    (h₁ : c₁ ^ 2 + s₁ ^ 2 = 1)
    (h₂ : c₂ ^ 2 + s₂ ^ 2 = 1)
    (g₁ g₂ : Complex × ℝ) (r₁ r₂ : ℝ) :
    ((standardHeisenbergSimilarityCompactifiedContactMap h₁ g₁ r₁
        ).formalComposite
        (standardHeisenbergSimilarityCompactifiedContactMap h₂ g₂ r₂
        )).weight =
      (standardHeisenbergSimilarityCompactifiedContactMap
        (standardFiniteHeisenbergRotate_unit_comp h₁ h₂)
        (standardFiniteHeisenbergLeftTranslate g₁
          (standardFiniteHeisenbergRotate c₁ s₁
            (standardFiniteHeisenbergDilation r₁ g₂)))
        (r₁ * r₂)).weight := by
  rw [standardHeisenbergSimilarityCompactifiedContactMap_formalComposite_weight
    h₁ h₂ g₁ g₂ r₁ r₂]
  rw [standardHeisenbergSimilarityCompactifiedContactMap_weight
    (standardFiniteHeisenbergRotate_unit_comp h₁ h₂)
    (standardFiniteHeisenbergLeftTranslate g₁
      (standardFiniteHeisenbergRotate c₁ s₁
        (standardFiniteHeisenbergDilation r₁ g₂)))
    (r₁ * r₂)]

/-- Compactified similarities preserve finite boundary cross-ratios when the
dilation scale is nonzero. -/
theorem standardHeisenbergSimilarityCompactifiedContactMap_crossRatio_finite
    {c s : ℝ} (hunit : c ^ 2 + s ^ 2 = 1)
    (g : Complex × ℝ) (r : ℝ) (hr : r ≠ 0)
    (a b p d : Complex × ℝ) :
    standardHeisenbergBoundaryCrossRatio
        ((standardHeisenbergSimilarityCompactifiedContactMap hunit g r
          ).boundaryMap (some a))
        ((standardHeisenbergSimilarityCompactifiedContactMap hunit g r
          ).boundaryMap (some b))
        ((standardHeisenbergSimilarityCompactifiedContactMap hunit g r
          ).boundaryMap (some p))
        ((standardHeisenbergSimilarityCompactifiedContactMap hunit g r
          ).boundaryMap (some d)) =
      standardHeisenbergBoundaryCrossRatio
        (some a) (some b) (some p) (some d) := by
  simp [standardHeisenbergSimilarityCompactifiedContactMap]
  exact standardHeisenbergBoundaryCrossRatio_finite_similarity hunit g r hr
    a b p d

/-- Compactified similarities preserve first-infinity cross-ratio reductions
when the dilation scale is nonzero. -/
theorem standardHeisenbergSimilarityCompactifiedContactMap_crossRatio_infinity_first
    {c s : ℝ} (hunit : c ^ 2 + s ^ 2 = 1)
    (g : Complex × ℝ) (r : ℝ) (hr : r ≠ 0)
    (b p d : Complex × ℝ) :
    standardHeisenbergBoundaryCrossRatio
        ((standardHeisenbergSimilarityCompactifiedContactMap hunit g r
          ).boundaryMap none)
        ((standardHeisenbergSimilarityCompactifiedContactMap hunit g r
          ).boundaryMap (some b))
        ((standardHeisenbergSimilarityCompactifiedContactMap hunit g r
          ).boundaryMap (some p))
        ((standardHeisenbergSimilarityCompactifiedContactMap hunit g r
          ).boundaryMap (some d)) =
      standardHeisenbergBoundaryCrossRatio none (some b) (some p) (some d) := by
  simp [standardHeisenbergSimilarityCompactifiedContactMap]
  exact standardHeisenbergBoundaryCrossRatio_infinity_first_similarity
    hunit g r hr b p d

/-- Compactified similarities rescale finite boundary triple products by the
cube of the dilation contact weight. -/
theorem standardHeisenbergSimilarityCompactifiedContactMap_tripleProduct_finite
    {c s : ℝ} (hunit : c ^ 2 + s ^ 2 = 1)
    (g : Complex × ℝ) (r : ℝ) (a b p : Complex × ℝ) :
    standardHeisenbergBoundaryTripleProduct
        ((standardHeisenbergSimilarityCompactifiedContactMap hunit g r
          ).boundaryMap (some a))
        ((standardHeisenbergSimilarityCompactifiedContactMap hunit g r
          ).boundaryMap (some b))
        ((standardHeisenbergSimilarityCompactifiedContactMap hunit g r
          ).boundaryMap (some p)) =
      ((r ^ 2 : ℂ) ^ 3) *
        standardHeisenbergBoundaryTripleProduct (some a) (some b) (some p) := by
  simp [standardHeisenbergSimilarityCompactifiedContactMap]
  exact standardHeisenbergBoundaryTripleProduct_finite_similarity
    hunit g r a b p

/-- Compactified similarities rescale first-infinity boundary triple-product
reductions by the dilation contact weight. -/
theorem standardHeisenbergSimilarityCompactifiedContactMap_tripleProduct_infinity_left
    {c s : ℝ} (hunit : c ^ 2 + s ^ 2 = 1)
    (g : Complex × ℝ) (r : ℝ) (p q : Complex × ℝ) :
    standardHeisenbergBoundaryTripleProduct
        ((standardHeisenbergSimilarityCompactifiedContactMap hunit g r
          ).boundaryMap none)
        ((standardHeisenbergSimilarityCompactifiedContactMap hunit g r
          ).boundaryMap (some p))
        ((standardHeisenbergSimilarityCompactifiedContactMap hunit g r
          ).boundaryMap (some q)) =
      (r ^ 2 : ℂ) *
        standardHeisenbergBoundaryTripleProduct none (some p) (some q) := by
  simp [standardHeisenbergSimilarityCompactifiedContactMap]
  exact standardHeisenbergBoundaryTripleProduct_infinity_left_similarity
    hunit g r p q

/-- One-point compactified density candidate: finite chart fixed by the
standard contact-form calculation, infinity left as an explicit convention. -/
def standardHeisenbergContactVolumeDensityCandidate
    (infinityDensity : ℝ) :
    HeisenbergBoundaryPoint -> ℝ
  | none => infinityDensity
  | some p => standardFiniteHeisenbergContactVolumeDensity p

/-- The compactified density candidate restricts to coefficient `4` on the
finite Heisenberg chart. -/
theorem standardHeisenbergContactVolumeDensityCandidate_finite
    (infinityDensity : ℝ) (p : Complex × ℝ) :
    standardHeisenbergContactVolumeDensityCandidate infinityDensity
      (some p) = 4 :=
  rfl

/-- The compactified density candidate records the chosen density convention at
infinity. -/
theorem standardHeisenbergContactVolumeDensityCandidate_infinity
    (infinityDensity : ℝ) :
    standardHeisenbergContactVolumeDensityCandidate infinityDensity
      none = infinityDensity :=
  rfl

/-- A compactified affine contact map sends finite points to finite points, so
the compactified density candidate has finite value `4` on their images. -/
theorem standardHeisenbergContactVolumeDensityCandidate_compactified_finite
    (F : CompactifiedHeisenbergContactConformalMap)
    (infinityDensity : ℝ) (p : Complex × ℝ) :
    standardHeisenbergContactVolumeDensityCandidate infinityDensity
      (F.boundaryMap (some p)) = 4 := by
  rw [F.boundaryMap_finite]
  rfl

/-- The chosen compactified density convention at infinity is fixed by the
compactified affine contact maps. -/
theorem standardHeisenbergContactVolumeDensityCandidate_compactified_infinity
    (F : CompactifiedHeisenbergContactConformalMap)
    (infinityDensity : ℝ) :
    standardHeisenbergContactVolumeDensityCandidate infinityDensity
      (F.boundaryMap none) =
        standardHeisenbergContactVolumeDensityCandidate infinityDensity none := by
  rw [F.boundaryMap_infinity]

/-!
### Compactified second-chart contact overlap interface

The affine compactified maps above fix infinity.  A genuine compactified
atlas also needs transitions that send an omitted source pole to an omitted
target pole, with a partial finite-chart contact law on the overlap.  This is
the formal placeholder for inversion and other second-chart CR overlap maps.
-/

/-- A compactified boundary chart transition with partial finite-chart
contact-conformal law.

`sourcePole` is the point omitted by the source finite chart on this overlap,
and `targetPole` is its image omitted in the target chart.  For finite points
inside the finite overlap domain, the boundary map is represented by a finite
Heisenberg coordinate map and a pointwise contact weight. -/
structure CompactifiedHeisenbergContactChartTransition where
  sourcePole : HeisenbergBoundaryPoint
  targetPole : HeisenbergBoundaryPoint
  finitePart : PartialFiniteHeisenbergContactConformalMap
  boundaryMap : HeisenbergBoundaryPoint -> HeisenbergBoundaryPoint
  boundaryMap_sourcePole : boundaryMap sourcePole = targetPole
  boundaryMap_finite_on_domain :
    ∀ p hp, boundaryMap (some p) = some (finitePart.pointMap p hp)

namespace CompactifiedHeisenbergContactChartTransition

/-- Finite overlap pullback top coefficient. -/
def finitePullbackTopCoeff
    (T : CompactifiedHeisenbergContactChartTransition)
    (p : Complex × ℝ) (hp : T.finitePart.domain p) : ℝ :=
  T.finitePart.pullbackTopCoeff p hp

/-- The finite overlap density scales by the square of the pointwise contact
weight. -/
theorem finitePullbackTopCoeff_eq_weight_sq_density
    (T : CompactifiedHeisenbergContactChartTransition)
    (p : Complex × ℝ) (hp : T.finitePart.domain p) :
    T.finitePullbackTopCoeff p hp =
      (T.finitePart.weight p hp) ^ 2 *
        standardFiniteHeisenbergContactVolumeDensity p :=
  T.finitePart.pullbackTopCoeff_eq_weight_sq_density p hp

/-- On the finite overlap, the compactified density candidate evaluates in the
finite chart after transition. -/
theorem densityCandidate_finite_on_domain
    (T : CompactifiedHeisenbergContactChartTransition)
    (infinityDensity : ℝ)
    (p : Complex × ℝ) (hp : T.finitePart.domain p) :
    standardHeisenbergContactVolumeDensityCandidate infinityDensity
      (T.boundaryMap (some p)) = 4 := by
  rw [T.boundaryMap_finite_on_domain p hp]
  rfl

/-- The source pole is sent to the target pole by definition of the overlap.
-/
theorem sourcePole_maps_to_targetPole
    (T : CompactifiedHeisenbergContactChartTransition) :
    T.boundaryMap T.sourcePole = T.targetPole :=
  T.boundaryMap_sourcePole

end CompactifiedHeisenbergContactChartTransition

namespace CompactifiedHeisenbergContactConformalMap

/-- An affine compactified contact-conformal map fixing infinity is a chart
transition whose finite overlap is the whole finite chart. -/
def toChartTransition
    (F : CompactifiedHeisenbergContactConformalMap) :
    CompactifiedHeisenbergContactChartTransition where
  sourcePole := none
  targetPole := none
  finitePart := F.finitePart.toPartial
  boundaryMap := F.boundaryMap
  boundaryMap_sourcePole := F.boundaryMap_infinity
  boundaryMap_finite_on_domain := by
    intro p _
    exact F.boundaryMap_finite p

end CompactifiedHeisenbergContactConformalMap

/-- A second-chart contact package centered at an omitted boundary pole.

This is the CH2-native target for inversion-style overlap formulas: the
transition sends the omitted source pole to infinity in the target chart and
is contact-conformal on the finite overlap. -/
structure CompactifiedHeisenbergSecondChartContactData where
  omittedPole : HeisenbergBoundaryPoint
  transitionToSecondChart : CompactifiedHeisenbergContactChartTransition
  transition_sourcePole :
    transitionToSecondChart.sourcePole = omittedPole
  transition_targetPole_infinity :
    transitionToSecondChart.targetPole = none

namespace CompactifiedHeisenbergSecondChartContactData

/-- The omitted pole of a second chart maps to infinity. -/
theorem omittedPole_maps_to_infinity
    (S : CompactifiedHeisenbergSecondChartContactData) :
    S.transitionToSecondChart.boundaryMap S.omittedPole = none := by
  rw [← S.transition_sourcePole]
  rw [S.transitionToSecondChart.boundaryMap_sourcePole]
  exact S.transition_targetPole_infinity

/-- On the finite overlap of a second chart, the pullback top coefficient is
governed by the pointwise contact weight. -/
theorem finitePullbackTopCoeff_eq_weight_sq_density
    (S : CompactifiedHeisenbergSecondChartContactData)
    (p : Complex × ℝ)
    (hp : S.transitionToSecondChart.finitePart.domain p) :
    S.transitionToSecondChart.finitePullbackTopCoeff p hp =
      (S.transitionToSecondChart.finitePart.weight p hp) ^ 2 *
        standardFiniteHeisenbergContactVolumeDensity p :=
  S.transitionToSecondChart.finitePullbackTopCoeff_eq_weight_sq_density p hp

end CompactifiedHeisenbergSecondChartContactData

/-!
### Standard projective inversion chart

The standard Siegel coordinate swap `(Z₀,Z₁,Z₂) ↦ (Z₂,Z₁,Z₀)` sends the
finite Heisenberg origin to infinity and gives an explicit inversion formula
on the punctured finite chart.  The following definitions instantiate the
second-chart contact interface with that formula.  The contact-volume
calculation is written in terms of the pointwise weight
`4 / ((x^2+y^2)^2+t^2)`.
-/

/-- The finite Heisenberg origin. -/
def standardFiniteHeisenbergZero : Complex × ℝ :=
  (0, 0)

/-- Horizontal squared radius `x^2+y^2` in finite Heisenberg coordinates. -/
def standardFiniteHeisenbergRadiusSq (p : Complex × ℝ) : ℝ :=
  p.1.re ^ 2 + p.1.im ^ 2

/-- Denominator of the standard Heisenberg inversion:
`(x^2+y^2)^2+t^2`. -/
def standardFiniteHeisenbergInversionDenominator
    (p : Complex × ℝ) : ℝ :=
  standardFiniteHeisenbergRadiusSq p ^ 2 + p.2 ^ 2

@[simp]
theorem standardFiniteHeisenbergInversionDenominator_zero :
    standardFiniteHeisenbergInversionDenominator
      standardFiniteHeisenbergZero = 0 := by
  simp [standardFiniteHeisenbergInversionDenominator,
    standardFiniteHeisenbergRadiusSq, standardFiniteHeisenbergZero]

/-- The standard inversion denominator vanishes exactly at the finite
Heisenberg origin. -/
theorem standardFiniteHeisenbergInversionDenominator_eq_zero_iff
    (p : Complex × ℝ) :
    standardFiniteHeisenbergInversionDenominator p = 0 ↔
      p = standardFiniteHeisenbergZero := by
  constructor
  · intro hden
    have hsum :
        (p.1.re ^ 2 + p.1.im ^ 2) ^ 2 + p.2 ^ 2 = 0 := by
      simpa [standardFiniteHeisenbergInversionDenominator,
        standardFiniteHeisenbergRadiusSq] using hden
    have ht : p.2 = 0 := by
      nlinarith [sq_nonneg ((p.1.re ^ 2 + p.1.im ^ 2) : ℝ),
        sq_nonneg p.2]
    have hr : p.1.re ^ 2 + p.1.im ^ 2 = 0 := by
      nlinarith [sq_nonneg ((p.1.re ^ 2 + p.1.im ^ 2) : ℝ),
        sq_nonneg p.2]
    have hx : p.1.re = 0 := by
      nlinarith [sq_nonneg p.1.re, sq_nonneg p.1.im]
    have hy : p.1.im = 0 := by
      nlinarith [sq_nonneg p.1.re, sq_nonneg p.1.im]
    apply Prod.ext
    · apply Complex.ext <;> simp [standardFiniteHeisenbergZero, hx, hy]
    · simpa [standardFiniteHeisenbergZero] using ht
  · intro hp
    rw [hp]
    exact standardFiniteHeisenbergInversionDenominator_zero

/-- Away from the finite origin, the standard inversion denominator is
nonzero. -/
theorem standardFiniteHeisenbergInversionDenominator_ne_zero_of_ne_zero
    (p : Complex × ℝ) (hp : p ≠ standardFiniteHeisenbergZero) :
    standardFiniteHeisenbergInversionDenominator p ≠ 0 := by
  intro hden
  exact hp ((standardFiniteHeisenbergInversionDenominator_eq_zero_iff p).mp hden)

/-- The Siegel coordinate swap sends infinity to the finite Heisenberg origin.
-/
theorem standardSiegelCoordinateSwap_infinity_eq_zero :
    standardSiegelCoordinateSwap (standardHeisenbergLift none) =
      standardFiniteHeisenbergLift standardFiniteHeisenbergZero := by
  funext i
  fin_cases i <;>
    simp [standardSiegelCoordinateSwap, standardHeisenbergLift,
      standardFiniteHeisenbergLift, standardFiniteHeisenbergZero,
      Complex.normSq]

/-- The Siegel coordinate swap sends the finite Heisenberg origin to infinity.
-/
theorem standardSiegelCoordinateSwap_zero_eq_infinity :
    standardSiegelCoordinateSwap
      (standardFiniteHeisenbergLift standardFiniteHeisenbergZero) =
        standardHeisenbergLift none := by
  funext i
  fin_cases i <;>
    simp [standardSiegelCoordinateSwap, standardHeisenbergLift,
      standardFiniteHeisenbergLift, standardFiniteHeisenbergZero,
      Complex.normSq]

/-- Standard Heisenberg inversion induced by the Siegel coordinate swap on the
punctured finite chart.

For `zeta=x+iy`, `r=x^2+y^2`, and `D=r^2+t^2`, this is
`x' = 2(-rx+ty)/D`, `y' = 2(-tx-ry)/D`, and `t'=-4t/D`. -/
noncomputable def standardFiniteHeisenbergInversion
    (p : Complex × ℝ) : Complex × ℝ :=
  let r := standardFiniteHeisenbergRadiusSq p
  let D := standardFiniteHeisenbergInversionDenominator p
  (({ re := 2 * (-(r * p.1.re) + p.2 * p.1.im) / D
      im := 2 * (-(p.2 * p.1.re) - r * p.1.im) / D } : Complex),
    -4 * p.2 / D)

/-- Projective scalar comparing the Siegel coordinate swap of a finite lift
with the finite lift of the explicit Heisenberg inversion. -/
noncomputable def standardFiniteHeisenbergInversionProjectiveScalar
    (p : Complex × ℝ) : Complex :=
  let r := standardFiniteHeisenbergRadiusSq p
  let D := standardFiniteHeisenbergInversionDenominator p
  { re := -2 * r / D
    im := -2 * p.2 / D }

/-- On the punctured finite chart, the inversion projective scalar is nonzero.
-/
theorem standardFiniteHeisenbergInversionProjectiveScalar_ne_zero
    (p : Complex × ℝ)
    (hp : standardFiniteHeisenbergInversionDenominator p ≠ 0) :
    standardFiniteHeisenbergInversionProjectiveScalar p ≠ 0 := by
  intro hzero
  have hre : -2 * standardFiniteHeisenbergRadiusSq p /
      standardFiniteHeisenbergInversionDenominator p = 0 := by
    simpa [standardFiniteHeisenbergInversionProjectiveScalar] using
      congrArg Complex.re hzero
  have him : -2 * p.2 /
      standardFiniteHeisenbergInversionDenominator p = 0 := by
    simpa [standardFiniteHeisenbergInversionProjectiveScalar] using
      congrArg Complex.im hzero
  have hr : standardFiniteHeisenbergRadiusSq p = 0 := by
    have hmul : -2 * standardFiniteHeisenbergRadiusSq p = 0 := by
      exact (div_eq_zero_iff.mp hre).resolve_right hp
    nlinarith
  have ht : p.2 = 0 := by
    have hmul : -2 * p.2 = 0 := by
      exact (div_eq_zero_iff.mp him).resolve_right hp
    nlinarith
  apply hp
  simp [standardFiniteHeisenbergInversionDenominator, hr, ht]

/-- Squared horizontal radius of the explicit Heisenberg inversion. -/
theorem standardFiniteHeisenbergInversion_normSq
    (p : Complex × ℝ)
    (hp : standardFiniteHeisenbergInversionDenominator p ≠ 0) :
    Complex.normSq (standardFiniteHeisenbergInversion p).1 =
      4 * standardFiniteHeisenbergRadiusSq p /
        standardFiniteHeisenbergInversionDenominator p := by
  let x := p.1.re
  let y := p.1.im
  let t := p.2
  let r := x ^ 2 + y ^ 2
  let D := r ^ 2 + t ^ 2
  have hD : D ≠ 0 := by
    simpa [D, r, x, y, t, standardFiniteHeisenbergInversionDenominator,
      standardFiniteHeisenbergRadiusSq] using hp
  dsimp [standardFiniteHeisenbergInversion,
    standardFiniteHeisenbergRadiusSq,
    standardFiniteHeisenbergInversionDenominator, Complex.normSq]
  change
    (2 * (-(r * x) + t * y) / D) *
        (2 * (-(r * x) + t * y) / D) +
      (2 * (-(t * x) - r * y) / D) *
        (2 * (-(t * x) - r * y) / D) =
        4 * r / D
  field_simp [hD]
  simp [D, r]
  ring_nf

/-- Horizontal squared radius of the inverted point. -/
theorem standardFiniteHeisenbergRadiusSq_inversion
    (p : Complex × ℝ)
    (hp : standardFiniteHeisenbergInversionDenominator p ≠ 0) :
    standardFiniteHeisenbergRadiusSq
        (standardFiniteHeisenbergInversion p) =
      4 * standardFiniteHeisenbergRadiusSq p /
        standardFiniteHeisenbergInversionDenominator p := by
  calc
    standardFiniteHeisenbergRadiusSq
        (standardFiniteHeisenbergInversion p) =
      Complex.normSq (standardFiniteHeisenbergInversion p).1 := by
        simp [standardFiniteHeisenbergRadiusSq, Complex.normSq]
        ring
    _ = 4 * standardFiniteHeisenbergRadiusSq p /
        standardFiniteHeisenbergInversionDenominator p :=
      standardFiniteHeisenbergInversion_normSq p hp

/-- The standard inversion denominator transforms by reciprocal scaling. -/
theorem standardFiniteHeisenbergInversionDenominator_inversion
    (p : Complex × ℝ)
    (hp : standardFiniteHeisenbergInversionDenominator p ≠ 0) :
    standardFiniteHeisenbergInversionDenominator
        (standardFiniteHeisenbergInversion p) =
      16 / standardFiniteHeisenbergInversionDenominator p := by
  let x := p.1.re
  let y := p.1.im
  let t := p.2
  let r := x ^ 2 + y ^ 2
  let D := r ^ 2 + t ^ 2
  have hD : D ≠ 0 := by
    simpa [D, r, x, y, t, standardFiniteHeisenbergInversionDenominator,
      standardFiniteHeisenbergRadiusSq] using hp
  have hrad := standardFiniteHeisenbergRadiusSq_inversion p hp
  dsimp [standardFiniteHeisenbergInversionDenominator]
  rw [hrad]
  dsimp [standardFiniteHeisenbergInversion,
    standardFiniteHeisenbergInversionDenominator,
    standardFiniteHeisenbergRadiusSq]
  change (4 * r / D) ^ 2 + (-4 * t / D) ^ 2 = 16 / D
  field_simp [hD]
  simp [D]
  ring_nf

/-- The denominator of the inverted point is nonzero on the punctured chart. -/
theorem standardFiniteHeisenbergInversionDenominator_inversion_ne_zero
    (p : Complex × ℝ)
    (hp : standardFiniteHeisenbergInversionDenominator p ≠ 0) :
    standardFiniteHeisenbergInversionDenominator
        (standardFiniteHeisenbergInversion p) ≠ 0 := by
  rw [standardFiniteHeisenbergInversionDenominator_inversion p hp]
  exact div_ne_zero (by norm_num) hp

/-- The standard finite Heisenberg inversion is involutive on the punctured
finite chart. -/
theorem standardFiniteHeisenbergInversion_involutive
    (p : Complex × ℝ)
    (hp : standardFiniteHeisenbergInversionDenominator p ≠ 0) :
    standardFiniteHeisenbergInversion
        (standardFiniteHeisenbergInversion p) = p := by
  let x := p.1.re
  let y := p.1.im
  let t := p.2
  let r := x ^ 2 + y ^ 2
  let D := r ^ 2 + t ^ 2
  let q := standardFiniteHeisenbergInversion p
  have hD : D ≠ 0 := by
    simpa [D, r, x, y, t, standardFiniteHeisenbergInversionDenominator,
      standardFiniteHeisenbergRadiusSq] using hp
  have hradq : standardFiniteHeisenbergRadiusSq q = 4 * r / D := by
    simpa [q, D, r, x, y, t, standardFiniteHeisenbergRadiusSq,
      standardFiniteHeisenbergInversionDenominator] using
      standardFiniteHeisenbergRadiusSq_inversion p hp
  have hdenq : standardFiniteHeisenbergInversionDenominator q = 16 / D := by
    simpa [q, D, r, x, y, t, standardFiniteHeisenbergRadiusSq,
      standardFiniteHeisenbergInversionDenominator] using
      standardFiniteHeisenbergInversionDenominator_inversion p hp
  have hqre : q.1.re = 2 * (-(r * x) + t * y) / D := by
    simp [q, standardFiniteHeisenbergInversion, D, r, x, y, t,
      standardFiniteHeisenbergRadiusSq,
      standardFiniteHeisenbergInversionDenominator]
  have hqim : q.1.im = 2 * (-(t * x) - r * y) / D := by
    simp [q, standardFiniteHeisenbergInversion, D, r, x, y, t,
      standardFiniteHeisenbergRadiusSq,
      standardFiniteHeisenbergInversionDenominator]
  have hqt : q.2 = -4 * t / D := by
    simp [q, standardFiniteHeisenbergInversion, D, r, x, y, t,
      standardFiniteHeisenbergRadiusSq,
      standardFiniteHeisenbergInversionDenominator]
  change standardFiniteHeisenbergInversion q = p
  apply Prod.ext
  · apply Complex.ext
    · dsimp [standardFiniteHeisenbergInversion]
      change
        2 * (-(standardFiniteHeisenbergRadiusSq q * q.1.re) +
            q.2 * q.1.im) /
          standardFiniteHeisenbergInversionDenominator q = x
      rw [hradq, hdenq, hqre, hqim, hqt]
      field_simp [hD]
      simp [D]
      ring_nf
    · dsimp [standardFiniteHeisenbergInversion]
      change
        2 * (-(q.2 * q.1.re) -
            standardFiniteHeisenbergRadiusSq q * q.1.im) /
          standardFiniteHeisenbergInversionDenominator q = y
      rw [hradq, hdenq, hqre, hqim, hqt]
      field_simp [hD]
      simp [D]
      ring_nf
  · dsimp [standardFiniteHeisenbergInversion]
    change -4 * q.2 / standardFiniteHeisenbergInversionDenominator q = t
    rw [hdenq, hqt]
    field_simp [hD]
    ring_nf

/-- Horizontal coordinate of the explicit Heisenberg inversion as multiplication
by the projective scalar induced by the Siegel coordinate swap. -/
theorem standardFiniteHeisenbergInversion_horizontal_eq_scalar_mul
    (p : Complex × ℝ)
    (hp : standardFiniteHeisenbergInversionDenominator p ≠ 0) :
    (standardFiniteHeisenbergInversion p).1 =
      standardFiniteHeisenbergInversionProjectiveScalar p * p.1 := by
  let x := p.1.re
  let y := p.1.im
  let t := p.2
  let r := x ^ 2 + y ^ 2
  let D := r ^ 2 + t ^ 2
  have hD : D ≠ 0 := by
    simpa [D, r, x, y, t, standardFiniteHeisenbergInversionDenominator,
      standardFiniteHeisenbergRadiusSq] using hp
  apply Complex.ext
  · dsimp [standardFiniteHeisenbergInversion,
      standardFiniteHeisenbergInversionProjectiveScalar,
      standardFiniteHeisenbergRadiusSq,
      standardFiniteHeisenbergInversionDenominator]
    change
      2 * (-(r * x) + t * y) / D =
        (-2 * r / D) * x - (-2 * t / D) * y
    field_simp [hD]
    ring
  · dsimp [standardFiniteHeisenbergInversion,
      standardFiniteHeisenbergInversionProjectiveScalar,
      standardFiniteHeisenbergRadiusSq,
      standardFiniteHeisenbergInversionDenominator]
    change
      2 * (-(t * x) - r * y) / D =
        (-2 * r / D) * y + (-2 * t / D) * x
    field_simp [hD]
    ring

/-- The projective scalar sends the original finite-lift zero coordinate to
the unit third coordinate of the inverted finite lift. -/
theorem standardFiniteHeisenbergInversionProjectiveScalar_mul_lift_zero
    (p : Complex × ℝ)
    (hp : standardFiniteHeisenbergInversionDenominator p ≠ 0) :
    standardFiniteHeisenbergInversionProjectiveScalar p *
      standardFiniteHeisenbergLift p 0 = 1 := by
  let x := p.1.re
  let y := p.1.im
  let t := p.2
  let r := x ^ 2 + y ^ 2
  let D := r ^ 2 + t ^ 2
  have hD : D ≠ 0 := by
    simpa [D, r, x, y, t, standardFiniteHeisenbergInversionDenominator,
      standardFiniteHeisenbergRadiusSq] using hp
  have hD0 :
      (p.1.re ^ 2 + p.1.im ^ 2) ^ 2 + p.2 ^ 2 ≠ 0 := by
    simpa [standardFiniteHeisenbergInversionDenominator,
      standardFiniteHeisenbergRadiusSq] using hp
  apply Complex.ext
  · dsimp [standardFiniteHeisenbergInversionProjectiveScalar,
      standardFiniteHeisenbergLift, standardFiniteHeisenbergRadiusSq,
      standardFiniteHeisenbergInversionDenominator, Complex.normSq]
    simp
    field_simp [hD0]
    ring_nf
  · dsimp [standardFiniteHeisenbergInversionProjectiveScalar,
      standardFiniteHeisenbergLift, standardFiniteHeisenbergRadiusSq,
      standardFiniteHeisenbergInversionDenominator, Complex.normSq]
    simp
    field_simp [hD0]
    ring_nf

/-- The zero coordinate of the inverted finite lift is the projective scalar
itself. -/
theorem standardFiniteHeisenbergInversion_lift_zero_eq_scalar
    (p : Complex × ℝ)
    (hp : standardFiniteHeisenbergInversionDenominator p ≠ 0) :
    standardFiniteHeisenbergLift (standardFiniteHeisenbergInversion p) 0 =
      standardFiniteHeisenbergInversionProjectiveScalar p := by
  have hnorm := standardFiniteHeisenbergInversion_normSq p hp
  have hD0 :
      (p.1.re ^ 2 + p.1.im ^ 2) ^ 2 + p.2 ^ 2 ≠ 0 := by
    simpa [standardFiniteHeisenbergInversionDenominator,
      standardFiniteHeisenbergRadiusSq] using hp
  have hlift :
      standardFiniteHeisenbergLift (standardFiniteHeisenbergInversion p) 0 =
        ({ re := -Complex.normSq (standardFiniteHeisenbergInversion p).1 / 2
           im := (standardFiniteHeisenbergInversion p).2 / 2 } : Complex) := by
    apply Complex.ext <;>
      simp [standardFiniteHeisenbergLift]
  rw [hlift]
  apply Complex.ext
  · dsimp [standardFiniteHeisenbergInversionProjectiveScalar]
    simp [standardFiniteHeisenbergRadiusSq,
      standardFiniteHeisenbergInversionDenominator, hnorm]
    field_simp [hD0]
    ring_nf
  · dsimp [standardFiniteHeisenbergInversionProjectiveScalar,
      standardFiniteHeisenbergInversion,
      standardFiniteHeisenbergRadiusSq,
      standardFiniteHeisenbergInversionDenominator]
    simp
    field_simp [hD0]
    ring_nf

/-- On the punctured finite chart, the finite lift of the explicit Heisenberg
inversion is the Siegel coordinate swap of the original finite lift, up to the
checked projective scalar. -/
theorem standardFiniteHeisenbergInversion_lift_eq_scalar_siegelSwap
    (p : Complex × ℝ)
    (hp : standardFiniteHeisenbergInversionDenominator p ≠ 0) :
    standardFiniteHeisenbergLift (standardFiniteHeisenbergInversion p) =
      fun i =>
        standardFiniteHeisenbergInversionProjectiveScalar p *
          standardSiegelCoordinateSwap (standardFiniteHeisenbergLift p) i := by
  funext i
  fin_cases i
  · simpa [standardSiegelCoordinateSwap, standardFiniteHeisenbergLift]
      using standardFiniteHeisenbergInversion_lift_zero_eq_scalar p hp
  · simpa [standardSiegelCoordinateSwap, standardFiniteHeisenbergLift]
      using standardFiniteHeisenbergInversion_horizontal_eq_scalar_mul p hp
  · simpa [standardSiegelCoordinateSwap, standardFiniteHeisenbergLift]
      using (standardFiniteHeisenbergInversionProjectiveScalar_mul_lift_zero
        p hp).symm

/-- Projective form of the punctured finite-chart identity: the explicit
Heisenberg inversion is exactly the boundary chart expression induced by the
Siegel coordinate swap. -/
theorem standardFiniteHeisenbergInversion_projectivelyEquivalent_siegelSwap
    (p : Complex × ℝ)
    (hp : standardFiniteHeisenbergInversionDenominator p ≠ 0) :
    standardSiegelProjectivelyEquivalent
      (standardSiegelCoordinateSwap (standardFiniteHeisenbergLift p))
      (standardFiniteHeisenbergLift (standardFiniteHeisenbergInversion p)) := by
  exact
    ⟨standardFiniteHeisenbergInversionProjectiveScalar p,
      standardFiniteHeisenbergInversionProjectiveScalar_ne_zero p hp,
      standardFiniteHeisenbergInversion_lift_eq_scalar_siegelSwap p hp⟩

/-- The finite boundary pair kernel transforms under standard inversion by
the projective scalar factors coming from the Siegel coordinate swap. -/
theorem standardFiniteHeisenbergPairKernel_inversion
    (p q : Complex × ℝ)
    (hp : standardFiniteHeisenbergInversionDenominator p ≠ 0)
    (hq : standardFiniteHeisenbergInversionDenominator q ≠ 0) :
    standardFiniteHeisenbergPairKernel
        (standardFiniteHeisenbergInversion p)
        (standardFiniteHeisenbergInversion q) =
      standardFiniteHeisenbergInversionProjectiveScalar p *
        star (standardFiniteHeisenbergInversionProjectiveScalar q) *
          standardFiniteHeisenbergPairKernel p q := by
  calc
    standardFiniteHeisenbergPairKernel
        (standardFiniteHeisenbergInversion p)
        (standardFiniteHeisenbergInversion q) =
      standardSiegelHermitian
        (standardFiniteHeisenbergLift (standardFiniteHeisenbergInversion p))
        (standardFiniteHeisenbergLift (standardFiniteHeisenbergInversion q)) := by
        rw [standardFiniteHeisenbergLift_pairKernel]
    _ =
      standardSiegelHermitian
        (fun i =>
          standardFiniteHeisenbergInversionProjectiveScalar p *
            standardSiegelCoordinateSwap (standardFiniteHeisenbergLift p) i)
        (fun i =>
          standardFiniteHeisenbergInversionProjectiveScalar q *
            standardSiegelCoordinateSwap (standardFiniteHeisenbergLift q) i) := by
        rw [standardFiniteHeisenbergInversion_lift_eq_scalar_siegelSwap p hp]
        rw [standardFiniteHeisenbergInversion_lift_eq_scalar_siegelSwap q hq]
    _ =
      standardFiniteHeisenbergInversionProjectiveScalar p *
        star (standardFiniteHeisenbergInversionProjectiveScalar q) *
          standardSiegelHermitian
            (standardSiegelCoordinateSwap (standardFiniteHeisenbergLift p))
            (standardSiegelCoordinateSwap (standardFiniteHeisenbergLift q)) := by
        rw [standardSiegelHermitian_smul_smul]
    _ =
      standardFiniteHeisenbergInversionProjectiveScalar p *
        star (standardFiniteHeisenbergInversionProjectiveScalar q) *
          standardSiegelHermitian
            (standardFiniteHeisenbergLift p)
            (standardFiniteHeisenbergLift q) := by
        rw [standardSiegelCoordinateSwap_isometry]
    _ =
      standardFiniteHeisenbergInversionProjectiveScalar p *
        star (standardFiniteHeisenbergInversionProjectiveScalar q) *
          standardFiniteHeisenbergPairKernel p q := by
        rw [standardFiniteHeisenbergLift_pairKernel]

/-- Pairing an inverted finite point with the finite origin recovers the
projective scalar of the inversion. -/
theorem standardFiniteHeisenbergPairKernel_inversion_zero_right
    (p : Complex × ℝ)
    (hp : standardFiniteHeisenbergInversionDenominator p ≠ 0) :
    standardFiniteHeisenbergPairKernel
        (standardFiniteHeisenbergInversion p)
        standardFiniteHeisenbergZero =
      standardFiniteHeisenbergInversionProjectiveScalar p := by
  rw [← standardFiniteHeisenbergInversion_lift_zero_eq_scalar p hp]
  simp [standardFiniteHeisenbergPairKernel, standardFiniteHeisenbergLift,
    standardFiniteHeisenbergZero, Complex.normSq]
  ring

/-- Pairing the finite origin with an inverted finite point gives the conjugate
projective scalar of the inversion. -/
theorem standardFiniteHeisenbergPairKernel_inversion_zero_left
    (p : Complex × ℝ)
    (hp : standardFiniteHeisenbergInversionDenominator p ≠ 0) :
    standardFiniteHeisenbergPairKernel
        standardFiniteHeisenbergZero
        (standardFiniteHeisenbergInversion p) =
      star (standardFiniteHeisenbergInversionProjectiveScalar p) := by
  calc
    standardFiniteHeisenbergPairKernel
        standardFiniteHeisenbergZero
        (standardFiniteHeisenbergInversion p) =
      star (standardFiniteHeisenbergPairKernel
        (standardFiniteHeisenbergInversion p)
        standardFiniteHeisenbergZero) := by
        simpa [standardHeisenbergPairing_finiteKernel] using
          standardHeisenbergPairing_conj_symm
            (some (standardFiniteHeisenbergInversion p))
            (some standardFiniteHeisenbergZero)
    _ = star (standardFiniteHeisenbergInversionProjectiveScalar p) := by
      rw [standardFiniteHeisenbergPairKernel_inversion_zero_right p hp]

/-- The finite-point boundary cross-ratio is invariant under the standard
compactified inversion on the punctured finite chart. -/
theorem standardHeisenbergBoundaryCrossRatio_finite_inversion
    (a b c d : Complex × ℝ)
    (ha : standardFiniteHeisenbergInversionDenominator a ≠ 0)
    (hb : standardFiniteHeisenbergInversionDenominator b ≠ 0)
    (hc : standardFiniteHeisenbergInversionDenominator c ≠ 0)
    (hd : standardFiniteHeisenbergInversionDenominator d ≠ 0) :
    standardHeisenbergBoundaryCrossRatio
        (some (standardFiniteHeisenbergInversion a))
        (some (standardFiniteHeisenbergInversion b))
        (some (standardFiniteHeisenbergInversion c))
        (some (standardFiniteHeisenbergInversion d)) =
      standardHeisenbergBoundaryCrossRatio
        (some a) (some b) (some c) (some d) := by
  let αa := standardFiniteHeisenbergInversionProjectiveScalar a
  let αb := standardFiniteHeisenbergInversionProjectiveScalar b
  let αc := standardFiniteHeisenbergInversionProjectiveScalar c
  let αd := standardFiniteHeisenbergInversionProjectiveScalar d
  have hαa : αa ≠ 0 := by
    simpa [αa] using
      standardFiniteHeisenbergInversionProjectiveScalar_ne_zero a ha
  have hαb : αb ≠ 0 := by
    simpa [αb] using
      standardFiniteHeisenbergInversionProjectiveScalar_ne_zero b hb
  have hαc : αc ≠ 0 := by
    simpa [αc] using
      standardFiniteHeisenbergInversionProjectiveScalar_ne_zero c hc
  have hαd : αd ≠ 0 := by
    simpa [αd] using
      standardFiniteHeisenbergInversionProjectiveScalar_ne_zero d hd
  rw [standardHeisenbergBoundaryCrossRatio,
    standardHeisenbergBoundaryCrossRatio]
  rw [standardHeisenbergPairing_finiteKernel]
  rw [standardHeisenbergPairing_finiteKernel]
  rw [standardHeisenbergPairing_finiteKernel]
  rw [standardHeisenbergPairing_finiteKernel]
  rw [standardHeisenbergPairing_finiteKernel]
  rw [standardHeisenbergPairing_finiteKernel]
  rw [standardHeisenbergPairing_finiteKernel]
  rw [standardHeisenbergPairing_finiteKernel]
  rw [standardFiniteHeisenbergPairKernel_inversion c a hc ha]
  rw [standardFiniteHeisenbergPairKernel_inversion d b hd hb]
  rw [standardFiniteHeisenbergPairKernel_inversion d a hd ha]
  rw [standardFiniteHeisenbergPairKernel_inversion c b hc hb]
  change
    (αc * star αa * standardFiniteHeisenbergPairKernel c a *
        (αd * star αb * standardFiniteHeisenbergPairKernel d b)) /
      (αd * star αa * standardFiniteHeisenbergPairKernel d a *
        (αc * star αb * standardFiniteHeisenbergPairKernel c b)) =
    standardFiniteHeisenbergPairKernel c a *
        standardFiniteHeisenbergPairKernel d b /
      (standardFiniteHeisenbergPairKernel d a *
        standardFiniteHeisenbergPairKernel c b)
  field_simp [hαa, hαb, hαc, hαd,
    (star_ne_zero).mpr hαa, (star_ne_zero).mpr hαb,
    (star_ne_zero).mpr hαc, (star_ne_zero).mpr hαd]

/-- The triple-product scalar produced by inversion is a product of three
norm-scalar factors. -/
theorem standardFiniteHeisenbergInversionTripleScale_eq_normProduct
    (a b c : Complex × ℝ) :
    (standardFiniteHeisenbergInversionProjectiveScalar a *
        star (standardFiniteHeisenbergInversionProjectiveScalar b)) *
      (standardFiniteHeisenbergInversionProjectiveScalar b *
        star (standardFiniteHeisenbergInversionProjectiveScalar c)) *
      (standardFiniteHeisenbergInversionProjectiveScalar c *
        star (standardFiniteHeisenbergInversionProjectiveScalar a)) =
    (standardFiniteHeisenbergInversionProjectiveScalar a *
        star (standardFiniteHeisenbergInversionProjectiveScalar a)) *
      (standardFiniteHeisenbergInversionProjectiveScalar b *
        star (standardFiniteHeisenbergInversionProjectiveScalar b)) *
      (standardFiniteHeisenbergInversionProjectiveScalar c *
        star (standardFiniteHeisenbergInversionProjectiveScalar c)) := by
  ring

/-- The finite-point boundary triple product transforms under standard
inversion by the product of the three projective scalar-pair factors.  In
particular, the Cartan phase changes only by a norm-scalar factor. -/
theorem standardHeisenbergBoundaryTripleProduct_finite_inversion
    (a b c : Complex × ℝ)
    (ha : standardFiniteHeisenbergInversionDenominator a ≠ 0)
    (hb : standardFiniteHeisenbergInversionDenominator b ≠ 0)
    (hc : standardFiniteHeisenbergInversionDenominator c ≠ 0) :
    standardHeisenbergBoundaryTripleProduct
        (some (standardFiniteHeisenbergInversion a))
        (some (standardFiniteHeisenbergInversion b))
        (some (standardFiniteHeisenbergInversion c)) =
      (standardFiniteHeisenbergInversionProjectiveScalar a *
          star (standardFiniteHeisenbergInversionProjectiveScalar b)) *
        (standardFiniteHeisenbergInversionProjectiveScalar b *
          star (standardFiniteHeisenbergInversionProjectiveScalar c)) *
        (standardFiniteHeisenbergInversionProjectiveScalar c *
          star (standardFiniteHeisenbergInversionProjectiveScalar a)) *
          standardHeisenbergBoundaryTripleProduct
            (some a) (some b) (some c) := by
  let αa := standardFiniteHeisenbergInversionProjectiveScalar a
  let αb := standardFiniteHeisenbergInversionProjectiveScalar b
  let αc := standardFiniteHeisenbergInversionProjectiveScalar c
  rw [standardHeisenbergBoundaryTripleProduct,
    standardHeisenbergBoundaryTripleProduct]
  rw [standardHeisenbergPairing_finiteKernel]
  rw [standardHeisenbergPairing_finiteKernel]
  rw [standardHeisenbergPairing_finiteKernel]
  rw [standardHeisenbergPairing_finiteKernel]
  rw [standardHeisenbergPairing_finiteKernel]
  rw [standardHeisenbergPairing_finiteKernel]
  rw [standardFiniteHeisenbergPairKernel_inversion a b ha hb]
  rw [standardFiniteHeisenbergPairKernel_inversion b c hb hc]
  rw [standardFiniteHeisenbergPairKernel_inversion c a hc ha]
  change
    -((αa * star αb * standardFiniteHeisenbergPairKernel a b) *
        (αb * star αc * standardFiniteHeisenbergPairKernel b c) *
        (αc * star αa * standardFiniteHeisenbergPairKernel c a)) =
      (αa * star αb) * (αb * star αc) * (αc * star αa) *
        -(standardFiniteHeisenbergPairKernel a b *
          standardFiniteHeisenbergPairKernel b c *
          standardFiniteHeisenbergPairKernel c a)
  ring

/-- Pointwise contact weight of the standard Heisenberg inversion. -/
noncomputable def standardFiniteHeisenbergInversionWeight
    (p : Complex × ℝ) : ℝ :=
  4 / standardFiniteHeisenbergInversionDenominator p

/-- Formal `x` derivative of the inversion contact weight. -/
noncomputable def standardFiniteHeisenbergInversionWeightDx
    (p : Complex × ℝ) : ℝ :=
  let r := standardFiniteHeisenbergRadiusSq p
  let D := standardFiniteHeisenbergInversionDenominator p
  (-16 * p.1.re * r / D ^ 2)

/-- Formal `y` derivative of the inversion contact weight. -/
noncomputable def standardFiniteHeisenbergInversionWeightDy
    (p : Complex × ℝ) : ℝ :=
  let r := standardFiniteHeisenbergRadiusSq p
  let D := standardFiniteHeisenbergInversionDenominator p
  (-16 * p.1.im * r / D ^ 2)

/-- Formal `t` derivative of the inversion contact weight. -/
noncomputable def standardFiniteHeisenbergInversionWeightDt
    (p : Complex × ℝ) : ℝ :=
  let D := standardFiniteHeisenbergInversionDenominator p
  (-8 * p.2 / D ^ 2)

/-- Formal exterior derivative of `lambda theta` from supplied coordinate
derivatives of the pointwise contact weight `lambda`. -/
def standardFiniteHeisenbergPointwiseDContactPullback
    (lambda lambda_x lambda_y lambda_t : ℝ)
    (p : Complex × ℝ) : RealThreeTwoForm :=
  { dt_dxCoeff := -lambda_x - 2 * p.1.im * lambda_t
    dt_dyCoeff := -lambda_y + 2 * p.1.re * lambda_t
    dx_dyCoeff :=
      2 * p.1.re * lambda_x + 2 * p.1.im * lambda_y + 4 * lambda }

/-- The top contact-volume coefficient of `lambda theta` wedged with its
formal exterior derivative is `lambda^2 theta wedge dtheta`. -/
theorem standardFiniteHeisenbergPointwiseContactVolumeCoeff
    (lambda lambda_x lambda_y lambda_t : ℝ)
    (p : Complex × ℝ) :
    ((standardFiniteHeisenbergContactForm p).scale lambda).wedgeTwoTopCoeff
      (standardFiniteHeisenbergPointwiseDContactPullback
        lambda lambda_x lambda_y lambda_t p) =
        lambda ^ 2 * standardFiniteHeisenbergContactVolumeDensity p := by
  simp [RealThreeOneForm.wedgeTwoTopCoeff,
    RealThreeOneForm.scale,
    standardFiniteHeisenbergPointwiseDContactPullback,
    standardFiniteHeisenbergContactForm,
    standardFiniteHeisenbergContactVolumeDensity]
  ring

/-- Partial contact-conformal package for the standard Heisenberg inversion on
the punctured finite chart. -/
noncomputable def standardFiniteHeisenbergInversionPartialContactConformalMap :
    PartialFiniteHeisenbergContactConformalMap where
  domain := fun p => standardFiniteHeisenbergInversionDenominator p ≠ 0
  pointMap := fun p _ => standardFiniteHeisenbergInversion p
  weight := fun p _ => standardFiniteHeisenbergInversionWeight p
  contactPullback := fun p _ =>
    (standardFiniteHeisenbergContactForm p).scale
      (standardFiniteHeisenbergInversionWeight p)
  dContactPullback := fun p _ =>
    standardFiniteHeisenbergPointwiseDContactPullback
      (standardFiniteHeisenbergInversionWeight p)
      (standardFiniteHeisenbergInversionWeightDx p)
      (standardFiniteHeisenbergInversionWeightDy p)
      (standardFiniteHeisenbergInversionWeightDt p) p
  contactPullback_eq := by
    intro p hp
    rfl
  pullbackTopCoeff_eq := by
    intro p hp
    exact standardFiniteHeisenbergPointwiseContactVolumeCoeff
      (standardFiniteHeisenbergInversionWeight p)
      (standardFiniteHeisenbergInversionWeightDx p)
      (standardFiniteHeisenbergInversionWeightDy p)
      (standardFiniteHeisenbergInversionWeightDt p) p

/-- Boundary map of the standard compactified Heisenberg inversion. -/
noncomputable def standardHeisenbergInversionBoundaryMap :
    HeisenbergBoundaryPoint -> HeisenbergBoundaryPoint
  | none => some standardFiniteHeisenbergZero
  | some p =>
      if standardFiniteHeisenbergInversionDenominator p = 0 then
        none
      else
        some (standardFiniteHeisenbergInversion p)

@[simp]
theorem standardHeisenbergInversionBoundaryMap_zero :
    standardHeisenbergInversionBoundaryMap
      (some standardFiniteHeisenbergZero) = none := by
  simp [standardHeisenbergInversionBoundaryMap]

@[simp]
theorem standardHeisenbergInversionBoundaryMap_infinity :
    standardHeisenbergInversionBoundaryMap none =
      some standardFiniteHeisenbergZero := by
  rfl

/-- The standard compactified Heisenberg inversion is an involution on the
one-point compactified boundary. -/
theorem standardHeisenbergInversionBoundaryMap_involutive
    (P : HeisenbergBoundaryPoint) :
    standardHeisenbergInversionBoundaryMap
        (standardHeisenbergInversionBoundaryMap P) = P := by
  cases P with
  | none =>
      simp [standardHeisenbergInversionBoundaryMap]
  | some p =>
      by_cases hden : standardFiniteHeisenbergInversionDenominator p = 0
      · have hpzero :
          p = standardFiniteHeisenbergZero :=
            (standardFiniteHeisenbergInversionDenominator_eq_zero_iff p).mp hden
        simp [standardHeisenbergInversionBoundaryMap, hpzero]
      · have hdenInv :
          standardFiniteHeisenbergInversionDenominator
              (standardFiniteHeisenbergInversion p) ≠ 0 :=
            standardFiniteHeisenbergInversionDenominator_inversion_ne_zero p hden
        have hinv :
          standardFiniteHeisenbergInversion
              (standardFiniteHeisenbergInversion p) = p :=
            standardFiniteHeisenbergInversion_involutive p hden
        simp [standardHeisenbergInversionBoundaryMap, hden, hdenInv, hinv]

/-- On the punctured finite chart, the compactified inversion boundary map is
the explicit finite Heisenberg inversion. -/
theorem standardHeisenbergInversionBoundaryMap_finite
    (p : Complex × ℝ)
    (hp : standardFiniteHeisenbergInversionDenominator p ≠ 0) :
    standardHeisenbergInversionBoundaryMap (some p) =
      some (standardFiniteHeisenbergInversion p) := by
  simp [standardHeisenbergInversionBoundaryMap, hp]

/-- Applying the compactified inversion boundary map to four finite punctured
points preserves their boundary cross-ratio. -/
theorem standardHeisenbergInversionBoundaryMap_crossRatio_finite
    (a b c d : Complex × ℝ)
    (ha : standardFiniteHeisenbergInversionDenominator a ≠ 0)
    (hb : standardFiniteHeisenbergInversionDenominator b ≠ 0)
    (hc : standardFiniteHeisenbergInversionDenominator c ≠ 0)
    (hd : standardFiniteHeisenbergInversionDenominator d ≠ 0) :
    standardHeisenbergBoundaryCrossRatio
        (standardHeisenbergInversionBoundaryMap (some a))
        (standardHeisenbergInversionBoundaryMap (some b))
        (standardHeisenbergInversionBoundaryMap (some c))
        (standardHeisenbergInversionBoundaryMap (some d)) =
      standardHeisenbergBoundaryCrossRatio
        (some a) (some b) (some c) (some d) := by
  simp [standardHeisenbergInversionBoundaryMap, ha, hb, hc, hd]
  exact standardHeisenbergBoundaryCrossRatio_finite_inversion
    a b c d ha hb hc hd

/-- Applying the compactified inversion boundary map to three finite punctured
points rescales their boundary triple product by the projective scalar-pair
factors of the inversion. -/
theorem standardHeisenbergInversionBoundaryMap_tripleProduct_finite
    (a b c : Complex × ℝ)
    (ha : standardFiniteHeisenbergInversionDenominator a ≠ 0)
    (hb : standardFiniteHeisenbergInversionDenominator b ≠ 0)
    (hc : standardFiniteHeisenbergInversionDenominator c ≠ 0) :
    standardHeisenbergBoundaryTripleProduct
        (standardHeisenbergInversionBoundaryMap (some a))
        (standardHeisenbergInversionBoundaryMap (some b))
        (standardHeisenbergInversionBoundaryMap (some c)) =
      (standardFiniteHeisenbergInversionProjectiveScalar a *
          star (standardFiniteHeisenbergInversionProjectiveScalar b)) *
        (standardFiniteHeisenbergInversionProjectiveScalar b *
          star (standardFiniteHeisenbergInversionProjectiveScalar c)) *
        (standardFiniteHeisenbergInversionProjectiveScalar c *
          star (standardFiniteHeisenbergInversionProjectiveScalar a)) *
          standardHeisenbergBoundaryTripleProduct
            (some a) (some b) (some c) := by
  simp [standardHeisenbergInversionBoundaryMap, ha, hb, hc]
  exact standardHeisenbergBoundaryTripleProduct_finite_inversion
    a b c ha hb hc

/-- Applying compactified inversion to a first-infinity cross-ratio reduction
preserves the value.  The point at infinity becomes the finite origin, while the
other entries use the punctured finite inversion. -/
theorem standardHeisenbergInversionBoundaryMap_crossRatio_infinity_first
    (b c d : Complex × ℝ)
    (hb : standardFiniteHeisenbergInversionDenominator b ≠ 0)
    (hc : standardFiniteHeisenbergInversionDenominator c ≠ 0)
    (hd : standardFiniteHeisenbergInversionDenominator d ≠ 0) :
    standardHeisenbergBoundaryCrossRatio
        (standardHeisenbergInversionBoundaryMap none)
        (standardHeisenbergInversionBoundaryMap (some b))
        (standardHeisenbergInversionBoundaryMap (some c))
        (standardHeisenbergInversionBoundaryMap (some d)) =
      standardHeisenbergBoundaryCrossRatio
        none (some b) (some c) (some d) := by
  let αb := standardFiniteHeisenbergInversionProjectiveScalar b
  let αc := standardFiniteHeisenbergInversionProjectiveScalar c
  let αd := standardFiniteHeisenbergInversionProjectiveScalar d
  have hαb : αb ≠ 0 := by
    simpa [αb] using
      standardFiniteHeisenbergInversionProjectiveScalar_ne_zero b hb
  have hαc : αc ≠ 0 := by
    simpa [αc] using
      standardFiniteHeisenbergInversionProjectiveScalar_ne_zero c hc
  have hαd : αd ≠ 0 := by
    simpa [αd] using
      standardFiniteHeisenbergInversionProjectiveScalar_ne_zero d hd
  simp [standardHeisenbergInversionBoundaryMap, hb, hc, hd]
  rw [standardHeisenbergBoundaryCrossRatio]
  rw [standardHeisenbergBoundaryCrossRatio_infinity_first_finiteKernel]
  rw [standardHeisenbergPairing_finiteKernel]
  rw [standardHeisenbergPairing_finiteKernel]
  rw [standardHeisenbergPairing_finiteKernel]
  rw [standardHeisenbergPairing_finiteKernel]
  rw [standardFiniteHeisenbergPairKernel_inversion_zero_right c hc]
  rw [standardFiniteHeisenbergPairKernel_inversion d b hd hb]
  rw [standardFiniteHeisenbergPairKernel_inversion_zero_right d hd]
  rw [standardFiniteHeisenbergPairKernel_inversion c b hc hb]
  change
    (αc * (αd * star αb * standardFiniteHeisenbergPairKernel d b)) /
      (αd * (αc * star αb * standardFiniteHeisenbergPairKernel c b)) =
    standardFiniteHeisenbergPairKernel d b /
      standardFiniteHeisenbergPairKernel c b
  field_simp [hαb, hαc, hαd,
    (star_ne_zero).mpr hαb, (star_ne_zero).mpr hαc,
    (star_ne_zero).mpr hαd]

/-- Applying compactified inversion to a first-infinity boundary triple-product
reduction rescales it by the product of the two norm-scalar factors carried by
the inverted finite entries. -/
theorem standardHeisenbergInversionBoundaryMap_tripleProduct_infinity_left
    (p q : Complex × ℝ)
    (hp : standardFiniteHeisenbergInversionDenominator p ≠ 0)
    (hq : standardFiniteHeisenbergInversionDenominator q ≠ 0) :
    standardHeisenbergBoundaryTripleProduct
        (standardHeisenbergInversionBoundaryMap none)
        (standardHeisenbergInversionBoundaryMap (some p))
        (standardHeisenbergInversionBoundaryMap (some q)) =
      (standardFiniteHeisenbergInversionProjectiveScalar p *
          star (standardFiniteHeisenbergInversionProjectiveScalar p)) *
        (standardFiniteHeisenbergInversionProjectiveScalar q *
          star (standardFiniteHeisenbergInversionProjectiveScalar q)) *
          standardHeisenbergBoundaryTripleProduct
            none (some p) (some q) := by
  let αp := standardFiniteHeisenbergInversionProjectiveScalar p
  let αq := standardFiniteHeisenbergInversionProjectiveScalar q
  simp [standardHeisenbergInversionBoundaryMap, hp, hq]
  rw [standardHeisenbergBoundaryTripleProduct]
  rw [standardHeisenbergBoundaryTripleProduct_infinity_left_finiteKernel]
  rw [standardHeisenbergPairing_finiteKernel]
  rw [standardHeisenbergPairing_finiteKernel]
  rw [standardHeisenbergPairing_finiteKernel]
  rw [standardFiniteHeisenbergPairKernel_inversion_zero_left p hp]
  rw [standardFiniteHeisenbergPairKernel_inversion p q hp hq]
  rw [standardFiniteHeisenbergPairKernel_inversion_zero_right q hq]
  change
    -(star αp *
        (αp * star αq * standardFiniteHeisenbergPairKernel p q) *
        αq) =
      (αp * star αp) * (αq * star αq) *
        -standardFiniteHeisenbergPairKernel p q
  ring

/-- Compactified chart-transition package for the standard Heisenberg
inversion.  The omitted source pole is the finite origin and the target pole
is infinity. -/
noncomputable def standardHeisenbergInversionChartTransition :
    CompactifiedHeisenbergContactChartTransition where
  sourcePole := some standardFiniteHeisenbergZero
  targetPole := none
  finitePart := standardFiniteHeisenbergInversionPartialContactConformalMap
  boundaryMap := standardHeisenbergInversionBoundaryMap
  boundaryMap_sourcePole := by
    simp
  boundaryMap_finite_on_domain := by
    intro p hp
    have hden : standardFiniteHeisenbergInversionDenominator p ≠ 0 := hp
    change standardHeisenbergInversionBoundaryMap (some p) =
      some (standardFiniteHeisenbergInversion p)
    simp [standardHeisenbergInversionBoundaryMap, hden]

/-- Standard Heisenberg inversion as a second-chart contact package. -/
noncomputable def standardHeisenbergInversionSecondChartContactData :
    CompactifiedHeisenbergSecondChartContactData where
  omittedPole := some standardFiniteHeisenbergZero
  transitionToSecondChart := standardHeisenbergInversionChartTransition
  transition_sourcePole := rfl
  transition_targetPole_infinity := rfl

/-- The standard Heisenberg inversion sends the finite origin to infinity. -/
theorem standardHeisenbergInversion_omittedPole_maps_to_infinity :
    standardHeisenbergInversionBoundaryMap
      (some standardFiniteHeisenbergZero) = none := by
  simp

/-- On the punctured finite chart, the standard inversion contact-volume
coefficient scales by the square of the explicit pointwise weight. -/
theorem standardFiniteHeisenbergInversion_pullbackTopCoeff
    (p : Complex × ℝ)
    (hp : standardFiniteHeisenbergInversionDenominator p ≠ 0) :
    (standardFiniteHeisenbergInversionPartialContactConformalMap
      |>.pullbackTopCoeff p hp) =
        standardFiniteHeisenbergInversionWeight p ^ 2 *
          standardFiniteHeisenbergContactVolumeDensity p :=
  (standardFiniteHeisenbergInversionPartialContactConformalMap
    |>.pullbackTopCoeff_eq_weight_sq_density p hp)

/-- Universe-lifted boundary cross-ratio readout.  This is useful for later
formal interfaces while remaining purely `CH2`-internal. -/
noncomputable def standardHeisenbergBoundaryCrossRatioULift
    (a b c d : ULift.{u} HeisenbergBoundaryPoint) : Complex :=
  standardHeisenbergBoundaryCrossRatio a.down b.down c.down d.down

/-- Universe-lifted boundary triple-product readout. -/
noncomputable def standardHeisenbergBoundaryTripleProductULift
    (a b c : ULift.{u} HeisenbergBoundaryPoint) : Complex :=
  standardHeisenbergBoundaryTripleProduct a.down b.down c.down

/-- Universe-lifted compactified contact-density candidate. -/
def standardHeisenbergContactVolumeDensityCandidateULift
    (infinityDensity : ℝ) :
    ULift.{u} HeisenbergBoundaryPoint -> ℝ :=
  fun p => standardHeisenbergContactVolumeDensityCandidate infinityDensity p.down

/-- The universe-lifted density candidate restricts to coefficient `4` on the
finite Heisenberg chart. -/
theorem standardHeisenbergContactVolumeDensityCandidateULift_finite
    (infinityDensity : ℝ) (p : Complex × ℝ) :
    standardHeisenbergContactVolumeDensityCandidateULift.{u}
      infinityDensity (ULift.up (some p)) = 4 :=
  rfl

/-- The universe-lifted density candidate records the chosen infinity
convention. -/
theorem standardHeisenbergContactVolumeDensityCandidateULift_infinity
    (infinityDensity : ℝ) :
    standardHeisenbergContactVolumeDensityCandidateULift.{u}
      infinityDensity (ULift.up (none : HeisenbergBoundaryPoint)) =
        infinityDensity :=
  rfl

/-- Abstract normalized-ball power-law kernel data for the CH2 core.

The structure records only the intrinsic normalized-ball formula and the basic
center/diagonal normalizations needed by the paper. -/
structure NormalizedBallKernelCore where
  Point : Type u
  exponent : Nat
  ballPair : Point -> Point -> Complex
  ballPair_conj_symm : ∀ z w : Point, ballPair w z = star (ballPair z w)
  center : Point
  ballPair_center_left : ∀ w : Point, ballPair center w = 0
  ballPair_center_right : ∀ z : Point, ballPair z center = 0
  diagonalBase_ne_zero : ∀ z : Point, (1 : Complex) - ballPair z z ≠ 0

namespace NormalizedBallKernelCore

variable (K : NormalizedBallKernelCore.{u})

/-- Hermitian pair base `1 - <z,w>` in the normalized ball chart. -/
def pairBase (z w : K.Point) : Complex :=
  (1 : Complex) - K.ballPair z w

/-- Diagonal base `1 - <z,z>`. -/
def diagonalBase (z : K.Point) : Complex :=
  K.pairBase z z

/-- Power-law kernel `K_gamma(z,w) = (1 - <z,w>)^(-gamma)`. -/
noncomputable def powerLawKernel (z w : K.Point) : Complex :=
  K.pairBase z w ^ (-(K.exponent : Int))

/-- Left-normalized power-law overlap. -/
noncomputable def leftNormalizedPowerRatio (z w : K.Point) : Complex :=
  K.powerLawKernel z w / K.powerLawKernel z z

/-- Left-normalized pair-base ratio `B(z,w)/B(z,z)`. -/
noncomputable def leftNormalizedBaseRatio (z w : K.Point) : Complex :=
  K.pairBase z w / K.diagonalBase z

/-- Cartan-type triple product formed from the normalized-ball pair base. -/
noncomputable def cartanTripleProduct
    (z1 z2 z3 : K.Point) : Complex :=
  - K.pairBase z1 z2 * K.pairBase z2 z3 * K.pairBase z3 z1

/-- The kernel is definitionally the pair base to the power-law exponent. -/
theorem powerLawKernel_eq_pairBase_power (z w : K.Point) :
    K.powerLawKernel z w =
      K.pairBase z w ^ (-(K.exponent : Int)) :=
  rfl

/-- The kernel diagonal is the diagonal base to the same exponent. -/
theorem powerLawKernel_diag_eq_diagonalBase_power (z : K.Point) :
    K.powerLawKernel z z =
      K.diagonalBase z ^ (-(K.exponent : Int)) :=
  rfl

/-- The left-normalized power ratio is the left-normalized base ratio raised
to the same power-law exponent. -/
theorem leftNormalizedPowerRatio_eq_baseRatio_power (z w : K.Point) :
    K.leftNormalizedPowerRatio z w =
      K.leftNormalizedBaseRatio z w ^ (-(K.exponent : Int)) := by
  unfold leftNormalizedPowerRatio powerLawKernel leftNormalizedBaseRatio
  unfold diagonalBase
  rw [div_zpow]

/-- The pair base is conjugate symmetric. -/
theorem pairBase_conj_symm (z w : K.Point) :
    K.pairBase w z = star (K.pairBase z w) := by
  simp [pairBase, K.ballPair_conj_symm z w, sub_eq_add_neg]

/-- Reversing a normalized-ball Cartan product conjugates it. -/
theorem cartanTripleProduct_reverse_eq_star
    (z1 z2 z3 : K.Point) :
    K.cartanTripleProduct z3 z2 z1 =
      star (K.cartanTripleProduct z1 z2 z3) := by
  unfold cartanTripleProduct
  rw [K.pairBase_conj_symm z2 z3]
  rw [K.pairBase_conj_symm z1 z2]
  rw [K.pairBase_conj_symm z3 z1]
  simp [mul_comm, mul_left_comm, mul_assoc]

/-- The pair base is normalized to `1` on the left at the ball center. -/
@[simp]
theorem pairBase_center_left (w : K.Point) :
    K.pairBase K.center w = 1 := by
  simp [pairBase, K.ballPair_center_left w]

/-- The pair base is normalized to `1` on the right at the ball center. -/
@[simp]
theorem pairBase_center_right (z : K.Point) :
    K.pairBase z K.center = 1 := by
  simp [pairBase, K.ballPair_center_right z]

/-- The diagonal base at the center is `1`. -/
@[simp]
theorem diagonalBase_center :
    K.diagonalBase K.center = 1 := by
  simp [diagonalBase]

/-- The diagonal kernel is nonzero. -/
theorem powerLawKernel_diag_ne_zero (z : K.Point) :
    K.powerLawKernel z z ≠ 0 := by
  unfold powerLawKernel pairBase
  exact zpow_ne_zero (-(K.exponent : Int)) (K.diagonalBase_ne_zero z)

/-- The left-normalized overlap is `1` on the diagonal. -/
theorem leftNormalizedPowerRatio_self (z : K.Point) :
    K.leftNormalizedPowerRatio z z = 1 := by
  unfold leftNormalizedPowerRatio
  exact div_self (K.powerLawKernel_diag_ne_zero z)

/-- The left-normalized overlap is `1` when the left input is the ball center.
-/
theorem leftNormalizedPowerRatio_center_left (w : K.Point) :
    K.leftNormalizedPowerRatio K.center w = 1 := by
  unfold leftNormalizedPowerRatio powerLawKernel
  have hleft : K.ballPair K.center w = 0 :=
    K.ballPair_center_left w
  have hdiag : K.ballPair K.center K.center = 0 :=
    K.ballPair_center_left K.center
  simp [pairBase, hleft, hdiag]

/-- The power-law kernel is Hermitian. -/
theorem powerLawKernel_hermitian (z w : K.Point) :
    K.powerLawKernel w z = star (K.powerLawKernel z w) := by
  unfold powerLawKernel
  rw [K.pairBase_conj_symm z w]
  rw [star_zpow₀]

/-- CH2-native left-normalized phase/contrast readout package.

This records the algebraic data needed to split the normalized ball ratio
into a unit-like phase factor and a real contrast profile.  The structure is
deliberately independent of any external application choice. -/
structure LeftNormalizedFactorizationCore where
  pairModulus : K.Point -> K.Point -> ℝ
  leftRadialWeight : K.Point -> ℝ
  leftNormalizedContrast : K.Point -> K.Point -> ℝ
  unitPairBase : K.Point -> K.Point -> Complex
  pairPhase : K.Point -> K.Point -> Complex
  contrastProfile : ℝ -> Complex
  baseRatio_factorization :
    ∀ z w : K.Point,
      K.leftNormalizedBaseRatio z w =
        unitPairBase z w * (leftNormalizedContrast z w : Complex)
  leftNormalizedContrast_eq_pairModulus_div_leftRadial :
    ∀ z w : K.Point,
      leftNormalizedContrast z w = pairModulus z w / leftRadialWeight z
  pairPhase_eq_unitPairBase_power :
    ∀ z w : K.Point,
      pairPhase z w = unitPairBase z w ^ (-(K.exponent : Int))
  contrastProfile_eq_powerLaw :
    ∀ r : ℝ, contrastProfile r = (r : Complex) ^ (-(K.exponent : Int))

namespace LeftNormalizedFactorizationCore

variable {K : NormalizedBallKernelCore.{u}}
  (F : K.LeftNormalizedFactorizationCore)

/-- The factorization package proves the normalized-ball kernel ratio is
phase times contrast profile. -/
theorem leftNormalizedPowerRatio_eq_phase_contrast
    (z w : K.Point) :
    K.leftNormalizedPowerRatio z w =
      F.pairPhase z w * F.contrastProfile (F.leftNormalizedContrast z w) := by
  rw [K.leftNormalizedPowerRatio_eq_baseRatio_power]
  rw [F.baseRatio_factorization z w]
  rw [F.pairPhase_eq_unitPairBase_power z w]
  rw [F.contrastProfile_eq_powerLaw (F.leftNormalizedContrast z w)]
  rw [mul_zpow]

/-- Readout label: the contrast coordinate packages pair modulus divided by
the left radial weight. -/
theorem leftNormalizedContrast_carries_pairAndLeftRadial
    (z w : K.Point) :
    F.leftNormalizedContrast z w =
      F.pairModulus z w / F.leftRadialWeight z :=
  F.leftNormalizedContrast_eq_pairModulus_div_leftRadial z w

/-- Readout label: the pair phase is the unit pair-base power. -/
theorem pairPhase_is_unitPairBase_power
    (z w : K.Point) :
    F.pairPhase z w =
      F.unitPairBase z w ^ (-(K.exponent : Int)) :=
  F.pairPhase_eq_unitPairBase_power z w

/-- Readout label: the contrast profile is the real contrast power law. -/
theorem contrastProfile_is_powerLaw
    (r : ℝ) :
    F.contrastProfile r =
      (r : Complex) ^ (-(K.exponent : Int)) :=
  F.contrastProfile_eq_powerLaw r

end LeftNormalizedFactorizationCore

end NormalizedBallKernelCore

/-- CH2-native invariant readout core.

This is the intrinsic replacement for application-specific channel
language.  A readout package is only allowed to map already-defined CH2
invariants to whatever labels a later application wants; it does not define
the invariants themselves. -/
structure CH2InvariantReadoutCore (K : NormalizedBallKernelCore.{u})
    (PairOut : Type vPair) (TripleOut : Type vTriple)
    (CrossOut : Type vCross) (ContactOut : Type vContact)
    (KernelOut : Type vKernel) where
  boundaryPair :
    HeisenbergBoundaryPoint -> HeisenbergBoundaryPoint -> PairOut
  boundaryTriple :
    HeisenbergBoundaryPoint -> HeisenbergBoundaryPoint ->
      HeisenbergBoundaryPoint -> TripleOut
  boundaryCrossRatio :
    HeisenbergBoundaryPoint -> HeisenbergBoundaryPoint ->
      HeisenbergBoundaryPoint -> HeisenbergBoundaryPoint -> CrossOut
  contactDensity : HeisenbergBoundaryPoint -> ContactOut
  kernelRatio : K.Point -> K.Point -> KernelOut

/-- The standard CH2 readout package: boundary pairing, Cartan triple product,
boundary cross-ratio, compactified contact-density convention, and
left-normalized normalized-ball kernel ratio. -/
noncomputable def standardCH2InvariantReadoutCore
    (K : NormalizedBallKernelCore.{u}) (infinityDensity : ℝ) :
    CH2InvariantReadoutCore K Complex Complex Complex ℝ Complex where
  boundaryPair := standardHeisenbergPairing
  boundaryTriple := standardHeisenbergBoundaryTripleProduct
  boundaryCrossRatio := standardHeisenbergBoundaryCrossRatio
  contactDensity := standardHeisenbergContactVolumeDensityCandidate infinityDensity
  kernelRatio := K.leftNormalizedPowerRatio

/-- The standard readout's boundary-pair slot is the Heisenberg boundary
pairing. -/
theorem standardCH2InvariantReadoutCore_boundaryPair
    (K : NormalizedBallKernelCore.{u}) (infinityDensity : ℝ)
    (p q : HeisenbergBoundaryPoint) :
    (standardCH2InvariantReadoutCore K infinityDensity).boundaryPair p q =
      standardHeisenbergPairing p q :=
  rfl

/-- The standard readout's triple slot is the Cartan-type Heisenberg boundary
triple product. -/
theorem standardCH2InvariantReadoutCore_boundaryTriple
    (K : NormalizedBallKernelCore.{u}) (infinityDensity : ℝ)
    (a b c : HeisenbergBoundaryPoint) :
    (standardCH2InvariantReadoutCore K infinityDensity).boundaryTriple a b c =
      standardHeisenbergBoundaryTripleProduct a b c :=
  rfl

/-- The standard readout's cross-ratio slot is the Heisenberg boundary
cross-ratio. -/
theorem standardCH2InvariantReadoutCore_boundaryCrossRatio
    (K : NormalizedBallKernelCore.{u}) (infinityDensity : ℝ)
    (a b c d : HeisenbergBoundaryPoint) :
    (standardCH2InvariantReadoutCore K infinityDensity).boundaryCrossRatio
        a b c d =
      standardHeisenbergBoundaryCrossRatio a b c d :=
  rfl

/-- On the finite chart, the standard readout's contact-density slot is the
checked coefficient `4`. -/
theorem standardCH2InvariantReadoutCore_contactDensity_finite
    (K : NormalizedBallKernelCore.{u}) (infinityDensity : ℝ)
    (p : Complex × ℝ) :
    (standardCH2InvariantReadoutCore K infinityDensity).contactDensity
        (some p) = 4 :=
  rfl

/-- At infinity, the standard readout records the chosen compactified density
convention. -/
theorem standardCH2InvariantReadoutCore_contactDensity_infinity
    (K : NormalizedBallKernelCore.{u}) (infinityDensity : ℝ) :
    (standardCH2InvariantReadoutCore K infinityDensity).contactDensity none =
      infinityDensity :=
  rfl

/-- The standard readout's kernel slot is the left-normalized power-law kernel
ratio. -/
theorem standardCH2InvariantReadoutCore_kernelRatio
    (K : NormalizedBallKernelCore.{u}) (infinityDensity : ℝ)
    (z w : K.Point) :
    (standardCH2InvariantReadoutCore K infinityDensity).kernelRatio z w =
      K.leftNormalizedPowerRatio z w :=
  rfl

/-- Concrete normalized affine two-ball chart for `CH2`.

This is the ordinary bounded-ball chart with coordinates in `C^2`. -/
structure ComplexTwoBallPoint where
  z1 : Complex
  z2 : Complex
  normSq_sum_lt_one :
    Complex.normSq z1 + Complex.normSq z2 < 1

/-- Hermitian pair in the concrete affine `C^2` ball chart. -/
noncomputable def complexTwoBallPair
    (z w : ComplexTwoBallPoint) : Complex :=
  z.z1 * star w.z1 + z.z2 * star w.z2

/-- The concrete two-ball pairing is Hermitian. -/
theorem complexTwoBallPair_conj_symm
    (z w : ComplexTwoBallPoint) :
    complexTwoBallPair w z = star (complexTwoBallPair z w) := by
  simp [complexTwoBallPair, mul_comm]

/-- The center of the concrete affine two-ball chart. -/
def complexTwoBallCenter : ComplexTwoBallPoint :=
  { z1 := 0
    z2 := 0
    normSq_sum_lt_one := by norm_num [Complex.normSq] }

/-- The concrete two-ball pairing vanishes when the left input is the center.
-/
theorem complexTwoBallPair_center_left
    (w : ComplexTwoBallPoint) :
    complexTwoBallPair complexTwoBallCenter w = 0 := by
  simp [complexTwoBallPair, complexTwoBallCenter]

/-- The concrete two-ball pairing vanishes when the right input is the center.
-/
theorem complexTwoBallPair_center_right
    (z : ComplexTwoBallPoint) :
    complexTwoBallPair z complexTwoBallCenter = 0 := by
  simp [complexTwoBallPair, complexTwoBallCenter]

/-- The concrete two-ball diagonal pairing is the real squared norm sum. -/
theorem complexTwoBallPair_self_eq_normSq_sum
    (z : ComplexTwoBallPoint) :
    complexTwoBallPair z z =
      ((Complex.normSq z.z1 + Complex.normSq z.z2 : ℝ) : Complex) := by
  simp [complexTwoBallPair, Complex.mul_conj]

/-- The concrete two-ball diagonal base `1 - <z,z>` is nonzero. -/
theorem complexTwoBallDiagonalBase_ne_zero
    (z : ComplexTwoBallPoint) :
    (1 : Complex) - complexTwoBallPair z z ≠ 0 := by
  rw [complexTwoBallPair_self_eq_normSq_sum z]
  intro hzero
  have hcast :
      (((1 : ℝ) -
        (Complex.normSq z.z1 + Complex.normSq z.z2) : ℝ) : Complex) = 0 := by
    simpa using hzero
  have hreal :
      (1 : ℝ) - (Complex.normSq z.z1 + Complex.normSq z.z2) = 0 :=
    Complex.ofReal_injective hcast
  have hpos :
      0 < (1 : ℝ) -
        (Complex.normSq z.z1 + Complex.normSq z.z2) :=
    sub_pos.mpr z.normSq_sum_lt_one
  rw [hreal] at hpos
  exact (lt_irrefl (0 : ℝ)) hpos

/-- The concrete affine two-ball chart instantiates the abstract normalized
ball kernel core. -/
noncomputable def complexTwoBallKernelCore
    (exponent : Nat) : NormalizedBallKernelCore where
  Point := ComplexTwoBallPoint
  exponent := exponent
  ballPair := complexTwoBallPair
  ballPair_conj_symm := complexTwoBallPair_conj_symm
  center := complexTwoBallCenter
  ballPair_center_left := complexTwoBallPair_center_left
  ballPair_center_right := complexTwoBallPair_center_right
  diagonalBase_ne_zero := complexTwoBallDiagonalBase_ne_zero

/-- In the concrete two-ball model, the abstract pair base is the usual
`1 - <z,w>` affine ball base. -/
theorem complexTwoBallKernelCore_pairBase
    (exponent : Nat) (z w : ComplexTwoBallPoint) :
    (complexTwoBallKernelCore exponent).pairBase z w =
      (1 : Complex) - complexTwoBallPair z w :=
  rfl

/-- In the concrete two-ball model, the abstract diagonal base is nonzero by
the open-ball condition. -/
theorem complexTwoBallKernelCore_diagonalBase_ne_zero
    (exponent : Nat) (z : ComplexTwoBallPoint) :
    (complexTwoBallKernelCore exponent).diagonalBase z ≠ 0 :=
  (complexTwoBallKernelCore exponent).diagonalBase_ne_zero z

/-- The Hilbert-space `C^2` model used for the analytic bounded ball. -/
abbrev ComplexEuclideanTwoSpace :=
  EuclideanSpace Complex (Fin 2)

/-- Concrete open unit ball in the Hilbert-space `C^2` model. -/
structure ComplexEuclideanTwoBallPoint where
  vec : ComplexEuclideanTwoSpace
  norm_lt_one : ‖vec‖ < 1

/-- Hermitian pair in the Hilbert-space `C^2` open-ball model. -/
noncomputable def complexEuclideanTwoBallPair
    (z w : ComplexEuclideanTwoBallPoint) : Complex :=
  inner Complex z.vec w.vec

/-- The Hilbert-space two-ball pairing is Hermitian. -/
theorem complexEuclideanTwoBallPair_conj_symm
    (z w : ComplexEuclideanTwoBallPoint) :
    complexEuclideanTwoBallPair w z =
      star (complexEuclideanTwoBallPair z w) := by
  change inner Complex w.vec z.vec = star (inner Complex z.vec w.vec)
  exact (inner_conj_symm (𝕜 := Complex) (x := w.vec) (y := z.vec)).symm

/-- The Hilbert-space two-ball center. -/
def complexEuclideanTwoBallCenter : ComplexEuclideanTwoBallPoint :=
  { vec := 0
    norm_lt_one := by simp }

/-- The Hilbert-space two-ball pairing vanishes on the left at the center. -/
theorem complexEuclideanTwoBallPair_center_left
    (w : ComplexEuclideanTwoBallPoint) :
    complexEuclideanTwoBallPair complexEuclideanTwoBallCenter w = 0 := by
  simp [complexEuclideanTwoBallPair, complexEuclideanTwoBallCenter]

/-- The Hilbert-space two-ball pairing vanishes on the right at the center. -/
theorem complexEuclideanTwoBallPair_center_right
    (z : ComplexEuclideanTwoBallPoint) :
    complexEuclideanTwoBallPair z complexEuclideanTwoBallCenter = 0 := by
  simp [complexEuclideanTwoBallPair, complexEuclideanTwoBallCenter]

/-- Cauchy-Schwarz makes the two-ball pair base `1 - <z,w>` nonzero. -/
theorem complexEuclideanTwoBallPairBase_ne_zero
    (z w : ComplexEuclideanTwoBallPoint) :
    (1 : Complex) - complexEuclideanTwoBallPair z w ≠ 0 := by
  intro hzero
  have hpair_eq_one : complexEuclideanTwoBallPair z w = 1 :=
    (sub_eq_zero.mp hzero).symm
  have hle :
      ‖complexEuclideanTwoBallPair z w‖ ≤ ‖z.vec‖ * ‖w.vec‖ := by
    simpa [complexEuclideanTwoBallPair] using
      norm_inner_le_norm (𝕜 := Complex) z.vec w.vec
  have hw_le : ‖w.vec‖ ≤ 1 :=
    le_of_lt w.norm_lt_one
  have hz_nonneg : 0 ≤ ‖z.vec‖ :=
    norm_nonneg z.vec
  have hmul_lt : ‖z.vec‖ * ‖w.vec‖ < 1 := by
    have hmul :
        ‖z.vec‖ * ‖w.vec‖ < (1 : ℝ) * 1 :=
      mul_lt_mul_of_lt_of_le_of_nonneg_of_pos
        z.norm_lt_one hw_le hz_nonneg zero_lt_one
    simpa using hmul
  have hone_le : (1 : ℝ) ≤ ‖z.vec‖ * ‖w.vec‖ := by
    simpa [hpair_eq_one] using hle
  exact (not_lt_of_ge hone_le) hmul_lt

/-- The Hilbert-space two-ball diagonal base is nonzero. -/
theorem complexEuclideanTwoBallDiagonalBase_ne_zero
    (z : ComplexEuclideanTwoBallPoint) :
    (1 : Complex) - complexEuclideanTwoBallPair z z ≠ 0 :=
  complexEuclideanTwoBallPairBase_ne_zero z z

/-- The Hilbert-space `C^2` open ball instantiates the abstract normalized
ball kernel core, with nonzero pair base available separately by
Cauchy-Schwarz. -/
noncomputable def complexEuclideanTwoBallKernelCore
    (exponent : Nat) : NormalizedBallKernelCore where
  Point := ComplexEuclideanTwoBallPoint
  exponent := exponent
  ballPair := complexEuclideanTwoBallPair
  ballPair_conj_symm := complexEuclideanTwoBallPair_conj_symm
  center := complexEuclideanTwoBallCenter
  ballPair_center_left := complexEuclideanTwoBallPair_center_left
  ballPair_center_right := complexEuclideanTwoBallPair_center_right
  diagonalBase_ne_zero := complexEuclideanTwoBallDiagonalBase_ne_zero

/-- In the Hilbert-space two-ball model, the abstract pair base is the usual
`1 - <z,w>` base. -/
theorem complexEuclideanTwoBallKernelCore_pairBase
    (exponent : Nat) (z w : ComplexEuclideanTwoBallPoint) :
    (complexEuclideanTwoBallKernelCore exponent).pairBase z w =
      (1 : Complex) - complexEuclideanTwoBallPair z w :=
  rfl

/-- In the Hilbert-space two-ball model, every pair base is nonzero. -/
theorem complexEuclideanTwoBallKernelCore_pairBase_ne_zero
    (exponent : Nat) (z w : ComplexEuclideanTwoBallPoint) :
    (complexEuclideanTwoBallKernelCore exponent).pairBase z w ≠ 0 :=
  complexEuclideanTwoBallPairBase_ne_zero z w

/-- The Hilbert-space two-ball diagonal pairing is the squared norm, coerced
to `Complex`. -/
theorem complexEuclideanTwoBallPair_self_eq_norm_sq
    (z : ComplexEuclideanTwoBallPoint) :
    complexEuclideanTwoBallPair z z =
      ((‖z.vec‖ ^ 2 : ℝ) : Complex) := by
  simp [complexEuclideanTwoBallPair, inner_self_eq_norm_sq_to_K]

/-- The Hilbert-space two-ball pair base `B(z,w)=1-<z,w>`. -/
noncomputable def complexEuclideanTwoBallPairBase
    (z w : ComplexEuclideanTwoBallPoint) : Complex :=
  (1 : Complex) - complexEuclideanTwoBallPair z w

/-- The Hilbert-space two-ball pair modulus `|B(z,w)|`. -/
noncomputable def complexEuclideanTwoBallPairModulus
    (z w : ComplexEuclideanTwoBallPoint) : ℝ :=
  ‖complexEuclideanTwoBallPairBase z w‖

/-- The Hilbert-space two-ball left radial weight `D(z)=1-||z||^2`. -/
noncomputable def complexEuclideanTwoBallLeftRadialWeight
    (z : ComplexEuclideanTwoBallPoint) : ℝ :=
  1 - ‖z.vec‖ ^ 2

/-- The Hilbert-space two-ball left-normalized contrast `|B(z,w)|/D(z)`. -/
noncomputable def complexEuclideanTwoBallLeftNormalizedContrast
    (z w : ComplexEuclideanTwoBallPoint) : ℝ :=
  complexEuclideanTwoBallPairModulus z w /
    complexEuclideanTwoBallLeftRadialWeight z

/-- The Hilbert-space two-ball unit pair base `B(z,w)/|B(z,w)|`. -/
noncomputable def complexEuclideanTwoBallUnitPairBase
    (z w : ComplexEuclideanTwoBallPoint) : Complex :=
  complexEuclideanTwoBallPairBase z w /
    (complexEuclideanTwoBallPairModulus z w : Complex)

/-- The Hilbert-space two-ball pair phase `unit(B(z,w))^(-gamma)`. -/
noncomputable def complexEuclideanTwoBallPairPhase
    (exponent : Nat) (z w : ComplexEuclideanTwoBallPoint) : Complex :=
  complexEuclideanTwoBallUnitPairBase z w ^ (-(exponent : Int))

/-- The Hilbert-space two-ball contrast profile `r^(-gamma)`. -/
noncomputable def complexEuclideanTwoBallContrastProfile
    (exponent : Nat) (r : ℝ) : Complex :=
  (r : Complex) ^ (-(exponent : Int))

/-- Pair modulus is nonzero because the pair base is nonzero. -/
theorem complexEuclideanTwoBallPairModulus_ne_zero
    (z w : ComplexEuclideanTwoBallPoint) :
    complexEuclideanTwoBallPairModulus z w ≠ 0 := by
  unfold complexEuclideanTwoBallPairModulus
  exact norm_ne_zero_iff.mpr (complexEuclideanTwoBallPairBase_ne_zero z w)

/-- The left radial weight is positive on the open ball. -/
theorem complexEuclideanTwoBallLeftRadialWeight_pos
    (z : ComplexEuclideanTwoBallPoint) :
    0 < complexEuclideanTwoBallLeftRadialWeight z := by
  unfold complexEuclideanTwoBallLeftRadialWeight
  have hnorm_nonneg : 0 ≤ ‖z.vec‖ := norm_nonneg z.vec
  have hsq_lt : ‖z.vec‖ ^ 2 < (1 : ℝ) := by
    have hmul :
        ‖z.vec‖ * ‖z.vec‖ < (1 : ℝ) * 1 :=
      mul_lt_mul_of_lt_of_le_of_nonneg_of_pos
        z.norm_lt_one z.norm_lt_one.le hnorm_nonneg zero_lt_one
    simpa [pow_two] using hmul
  exact sub_pos.mpr hsq_lt

/-- The left radial weight is nonzero on the open ball. -/
theorem complexEuclideanTwoBallLeftRadialWeight_ne_zero
    (z : ComplexEuclideanTwoBallPoint) :
    complexEuclideanTwoBallLeftRadialWeight z ≠ 0 :=
  ne_of_gt (complexEuclideanTwoBallLeftRadialWeight_pos z)

/-- The Hilbert-space two-ball diagonal base is the positive real left radial
weight, coerced to `Complex`. -/
theorem complexEuclideanTwoBallPairBase_diag_eq_leftRadialWeight_cast
    (z : ComplexEuclideanTwoBallPoint) :
    complexEuclideanTwoBallPairBase z z =
      (complexEuclideanTwoBallLeftRadialWeight z : Complex) := by
  unfold complexEuclideanTwoBallPairBase
  unfold complexEuclideanTwoBallLeftRadialWeight
  rw [complexEuclideanTwoBallPair_self_eq_norm_sq z]
  norm_num

/-- The Hilbert-space two-ball base ratio factors into unit pair base times
left-normalized real contrast. -/
theorem complexEuclideanTwoBallBaseRatio_factorization
    (exponent : Nat) (z w : ComplexEuclideanTwoBallPoint) :
    (complexEuclideanTwoBallKernelCore exponent).leftNormalizedBaseRatio z w =
      complexEuclideanTwoBallUnitPairBase z w *
        (complexEuclideanTwoBallLeftNormalizedContrast z w : Complex) := by
  unfold NormalizedBallKernelCore.leftNormalizedBaseRatio
  unfold NormalizedBallKernelCore.diagonalBase
  rw [complexEuclideanTwoBallKernelCore_pairBase exponent z w]
  rw [complexEuclideanTwoBallKernelCore_pairBase exponent z z]
  change
    complexEuclideanTwoBallPairBase z w /
        complexEuclideanTwoBallPairBase z z =
      complexEuclideanTwoBallUnitPairBase z w *
        (complexEuclideanTwoBallLeftNormalizedContrast z w : Complex)
  rw [complexEuclideanTwoBallPairBase_diag_eq_leftRadialWeight_cast z]
  unfold complexEuclideanTwoBallUnitPairBase
  unfold complexEuclideanTwoBallLeftNormalizedContrast
  have hMreal :
      complexEuclideanTwoBallPairModulus z w ≠ 0 :=
    complexEuclideanTwoBallPairModulus_ne_zero z w
  have hM :
      ((complexEuclideanTwoBallPairModulus z w : ℝ) : Complex) ≠ 0 := by
    intro h
    exact hMreal (Complex.ofReal_injective h)
  have hLreal :
      complexEuclideanTwoBallLeftRadialWeight z ≠ 0 :=
    complexEuclideanTwoBallLeftRadialWeight_ne_zero z
  have hL :
      ((complexEuclideanTwoBallLeftRadialWeight z : ℝ) : Complex) ≠ 0 := by
    intro h
    exact hLreal (Complex.ofReal_injective h)
  rw [Complex.ofReal_div]
  let a : Complex := complexEuclideanTwoBallPairBase z w
  let m : Complex := (complexEuclideanTwoBallPairModulus z w : Complex)
  let l : Complex := (complexEuclideanTwoBallLeftRadialWeight z : Complex)
  change a / l = (a / m) * (m / l)
  calc
    a / l = (a / m) * (m / l) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
      have hm : m⁻¹ * m = 1 := inv_mul_cancel₀ hM
      calc
        a * l⁻¹ = a * (m⁻¹ * m) * l⁻¹ := by rw [hm, mul_one]
        _ = (a * m⁻¹) * (m * l⁻¹) := by ring

/-- The natural left-normalized factorization package for the Hilbert-space
two-ball model. -/
noncomputable def complexEuclideanTwoBallNaturalFactorizationCore
    (exponent : Nat) :
    (complexEuclideanTwoBallKernelCore exponent).LeftNormalizedFactorizationCore where
  pairModulus := complexEuclideanTwoBallPairModulus
  leftRadialWeight := complexEuclideanTwoBallLeftRadialWeight
  leftNormalizedContrast := complexEuclideanTwoBallLeftNormalizedContrast
  unitPairBase := complexEuclideanTwoBallUnitPairBase
  pairPhase := complexEuclideanTwoBallPairPhase exponent
  contrastProfile := complexEuclideanTwoBallContrastProfile exponent
  baseRatio_factorization :=
    complexEuclideanTwoBallBaseRatio_factorization exponent
  leftNormalizedContrast_eq_pairModulus_div_leftRadial := by
    intro z w
    rfl
  pairPhase_eq_unitPairBase_power := by
    intro z w
    rfl
  contrastProfile_eq_powerLaw := by
    intro r
    rfl

/-- The concrete Hilbert-space two-ball normalized power ratio factors as
pair phase times contrast profile. -/
theorem complexEuclideanTwoBall_leftNormalizedPowerRatio_eq_phase_contrast
    (exponent : Nat) (z w : ComplexEuclideanTwoBallPoint) :
    (complexEuclideanTwoBallKernelCore exponent).leftNormalizedPowerRatio z w =
      complexEuclideanTwoBallPairPhase exponent z w *
        complexEuclideanTwoBallContrastProfile exponent
          (complexEuclideanTwoBallLeftNormalizedContrast z w) :=
  NormalizedBallKernelCore.LeftNormalizedFactorizationCore.leftNormalizedPowerRatio_eq_phase_contrast
    (complexEuclideanTwoBallNaturalFactorizationCore exponent) z w

/-- Integrated CH2-native calculus package.

This packages the normalized-ball kernel core, its left-normalized
phase/contrast factorization, and the standard boundary/contact invariant
readout.  It is deliberately application-independent: downstream labels can
only read from these CH2 invariants. -/
structure UniversalHermitianProjectiveCalculusCore where
  kernelCore : NormalizedBallKernelCore.{u}
  factorization : kernelCore.LeftNormalizedFactorizationCore
  infinityDensity : ℝ

namespace UniversalHermitianProjectiveCalculusCore

/-- The standard boundary/contact/kernel readout associated to a packaged
CH2 calculus core. -/
noncomputable def readout
    (P : UniversalHermitianProjectiveCalculusCore.{u}) :
    CH2InvariantReadoutCore P.kernelCore Complex Complex Complex ℝ Complex :=
  standardCH2InvariantReadoutCore P.kernelCore P.infinityDensity

theorem readout_boundaryPair
    (P : UniversalHermitianProjectiveCalculusCore.{u})
    (p q : HeisenbergBoundaryPoint) :
    P.readout.boundaryPair p q = standardHeisenbergPairing p q :=
  rfl

theorem readout_boundaryTriple
    (P : UniversalHermitianProjectiveCalculusCore.{u})
    (a b c : HeisenbergBoundaryPoint) :
    P.readout.boundaryTriple a b c =
      standardHeisenbergBoundaryTripleProduct a b c :=
  rfl

theorem readout_boundaryCrossRatio
    (P : UniversalHermitianProjectiveCalculusCore.{u})
    (a b c d : HeisenbergBoundaryPoint) :
    P.readout.boundaryCrossRatio a b c d =
      standardHeisenbergBoundaryCrossRatio a b c d :=
  rfl

theorem readout_contactDensity_finite
    (P : UniversalHermitianProjectiveCalculusCore.{u})
    (p : Complex × ℝ) :
    P.readout.contactDensity (some p) = 4 :=
  rfl

theorem readout_contactDensity_infinity
    (P : UniversalHermitianProjectiveCalculusCore.{u}) :
    P.readout.contactDensity none = P.infinityDensity :=
  rfl

theorem readout_kernelRatio_eq_leftNormalizedPowerRatio
    (P : UniversalHermitianProjectiveCalculusCore.{u})
    (z w : P.kernelCore.Point) :
    P.readout.kernelRatio z w =
      P.kernelCore.leftNormalizedPowerRatio z w :=
  rfl

/-- The packaged kernel readout factors into the packaged phase and contrast
readouts. -/
theorem readout_kernelRatio_eq_phase_contrast
    (P : UniversalHermitianProjectiveCalculusCore.{u})
    (z w : P.kernelCore.Point) :
    P.readout.kernelRatio z w =
      P.factorization.pairPhase z w *
        P.factorization.contrastProfile
          (P.factorization.leftNormalizedContrast z w) := by
  change P.kernelCore.leftNormalizedPowerRatio z w =
    P.factorization.pairPhase z w *
      P.factorization.contrastProfile
        (P.factorization.leftNormalizedContrast z w)
  exact P.factorization.leftNormalizedPowerRatio_eq_phase_contrast z w

end UniversalHermitianProjectiveCalculusCore

/-- Concrete integrated calculus package for the Hilbert-space open
two-ball model. -/
noncomputable def complexEuclideanTwoBallUniversalCalculusCore
    (exponent : Nat) (infinityDensity : ℝ) :
    UniversalHermitianProjectiveCalculusCore where
  kernelCore := complexEuclideanTwoBallKernelCore exponent
  factorization := complexEuclideanTwoBallNaturalFactorizationCore exponent
  infinityDensity := infinityDensity

/-- In the concrete Hilbert-space two-ball package, the standard readout's
kernel slot is exactly the unit-phase times contrast-profile factorization. -/
theorem complexEuclideanTwoBallUniversalCalculusCore_kernelRatio_eq_phase_contrast
    (exponent : Nat) (infinityDensity : ℝ)
    (z w : ComplexEuclideanTwoBallPoint) :
    (UniversalHermitianProjectiveCalculusCore.readout
        (complexEuclideanTwoBallUniversalCalculusCore exponent infinityDensity)).kernelRatio
        z w =
      complexEuclideanTwoBallPairPhase exponent z w *
        complexEuclideanTwoBallContrastProfile exponent
          (complexEuclideanTwoBallLeftNormalizedContrast z w) :=
  UniversalHermitianProjectiveCalculusCore.readout_kernelRatio_eq_phase_contrast
    (complexEuclideanTwoBallUniversalCalculusCore exponent infinityDensity) z w

end CH2Core
end UniversalHermitianClosureGeometryCH2
end Drk
