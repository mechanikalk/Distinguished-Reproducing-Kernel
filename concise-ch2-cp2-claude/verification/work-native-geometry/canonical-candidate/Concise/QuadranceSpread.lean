import Concise.GramTriangle
import Concise.CrossPole

/-!
# Quadrance and spread recovered from signed projection

The input is the actual signed Hermitian pairing on the common homogeneous
carrier. No quadrance, spread or projection law is an input field. The unique
orthogonal projection is constructed from the pairing and its incidence
equation. Normalized retained and discarded component norms then give two
readouts; their Gram-determinant and pair-modulus formulas are proved below.

This derives these geometric invariants within the existing scalar model.
It does not yet eliminate the complex arithmetic used by the pairing or its
normalization. Both signs are covered, and nonnull domains remain explicit;
no positivity assertion is made for arbitrary noncompact vectors.
-/

noncomputable section
namespace Concise.QuadranceSpread

open HermitianCycles

def PairDomain (compact : Bool) (x p : Homogeneous) : Prop :=
  signedHermitian compact x x ≠ 0 ∧ signedHermitian compact p p ≠ 0

theorem pairing_sub_left (compact : Bool) (x y p : Homogeneous) :
    signedHermitian compact (x - y) p =
      signedHermitian compact x p - signedHermitian compact y p := by
  cases compact <;> simp [signedHermitian, sub_mul] <;> ring

theorem pairing_sub_right (compact : Bool) (x y p : Homogeneous) :
    signedHermitian compact x (y - p) =
      signedHermitian compact x y - signedHermitian compact x p := by
  cases compact <;> simp [signedHermitian, star_sub, mul_sub] <;> ring

theorem pairing_smul_left (compact : Bool) (a : ℂ) (x p : Homogeneous) :
    signedHermitian compact (a • x) p = a * signedHermitian compact x p := by
  simpa using signedHermitian_smul compact a 1 x p

theorem pairing_smul_right (compact : Bool) (a : ℂ) (x p : Homogeneous) :
    signedHermitian compact x (a • p) = star a * signedHermitian compact x p := by
  simpa using signedHermitian_smul compact 1 a x p

theorem diagonal_star (compact : Bool) (x : Homogeneous) :
    star (signedHermitian compact x x) = signedHermitian compact x x :=
  (signedHermitian_swap compact x x).symm

theorem pair_product (compact : Bool) (x p : Homogeneous) :
    signedHermitian compact x p * signedHermitian compact p x =
      (Complex.normSq (signedHermitian compact x p) : ℂ) := by
  rw [signedHermitian_swap compact x p]
  exact Complex.mul_conj _

/-- The candidate projection is computed from the pairing, not postulated. -/
def projected (compact : Bool) (x p : Homogeneous) : Homogeneous :=
  x - (signedHermitian compact x p / signedHermitian compact p p) • p

def discarded (compact : Bool) (x p : Homogeneous) : Homogeneous :=
  x - projected compact x p

theorem projection_incident (compact : Bool) (x p : Homogeneous)
    (hp : signedHermitian compact p p ≠ 0) :
    signedHermitian compact (projected compact x p) p = 0 := by
  rw [projected, pairing_sub_left, pairing_smul_left, div_mul_cancel₀ _ hp, sub_self]

theorem discarded_eq (compact : Bool) (x p : Homogeneous) :
    discarded compact x p =
      (signedHermitian compact x p / signedHermitian compact p p) • p := by
  simp [discarded, projected]

/-- Incidence together with displacement along the pole determines the
projection uniquely. No independently supplied projection structure is used. -/
theorem projection_exists_unique (compact : Bool) (x p : Homogeneous)
    (hp : signedHermitian compact p p ≠ 0) :
    ∃! y : Homogeneous, signedHermitian compact y p = 0 ∧
      ∃ a : ℂ, x - y = a • p := by
  refine ⟨projected compact x p, ⟨projection_incident compact x p hp, ?_⟩, ?_⟩
  · exact ⟨signedHermitian compact x p / signedHermitian compact p p,
      discarded_eq compact x p⟩
  · rintro y ⟨hy, a, ha⟩
    have he := congrArg (fun v => signedHermitian compact v p) ha
    change signedHermitian compact (x - y) p = signedHermitian compact (a • p) p at he
    rw [pairing_sub_left, hy, sub_zero, pairing_smul_left] at he
    have hac : a = signedHermitian compact x p / signedHermitian compact p p :=
      (eq_div_iff hp).2 he.symm
    rw [hac] at ha
    unfold projected
    apply eq_sub_iff_add_eq.mpr
    rw [add_comm]
    exact (sub_eq_iff_eq_add.mp ha).symm

/-- The retained vector is orthogonal to the removed component. -/
theorem retained_discarded_orthogonal (compact : Bool) (x p : Homogeneous)
    (hp : signedHermitian compact p p ≠ 0) :
    signedHermitian compact (projected compact x p) (discarded compact x p) = 0 := by
  rw [discarded_eq, pairing_smul_right, projection_incident compact x p hp, mul_zero]

theorem mixed_projection_norm (compact : Bool) (x p : Homogeneous)
    (hp : signedHermitian compact p p ≠ 0) :
    signedHermitian compact x (projected compact x p) =
      signedHermitian compact (projected compact x p) (projected compact x p) := by
  have horth : signedHermitian compact p (projected compact x p) = 0 := by
    rw [signedHermitian_swap, projection_incident compact x p hp, star_zero]
  symm
  calc
    signedHermitian compact (projected compact x p) (projected compact x p) =
        signedHermitian compact x (projected compact x p) -
          (signedHermitian compact x p / signedHermitian compact p p) *
            signedHermitian compact p (projected compact x p) := by
      change signedHermitian compact
        (x - (signedHermitian compact x p / signedHermitian compact p p) • p)
        (projected compact x p) = _
      rw [pairing_sub_left, pairing_smul_left]
    _ = _ := by rw [horth, mul_zero, sub_zero]

theorem projected_norm (compact : Bool) (x p : Homogeneous)
    (hp : signedHermitian compact p p ≠ 0) :
    signedHermitian compact (projected compact x p) (projected compact x p) =
      signedHermitian compact x x -
        (Complex.normSq (signedHermitian compact x p) : ℂ) / signedHermitian compact p p := by
  rw [← mixed_projection_norm compact x p hp]
  conv_lhs => rhs; unfold projected
  rw [pairing_sub_right, pairing_smul_right, star_div₀, diagonal_star]
  rw [← signedHermitian_swap compact x p, ← pair_product compact x p]
  ring

theorem discarded_norm (compact : Bool) (x p : Homogeneous)
    (hp : signedHermitian compact p p ≠ 0) :
    signedHermitian compact (discarded compact x p) (discarded compact x p) =
      (Complex.normSq (signedHermitian compact x p) : ℂ) / signedHermitian compact p p := by
  rw [discarded_eq, signedHermitian_smul, star_div₀, diagonal_star,
    ← signedHermitian_swap compact x p, ← pair_product compact x p]
  field_simp [hp]

/-- Quadrance is the normalized norm retained after projecting away from p. -/
def quadrance (compact : Bool) (x p : Homogeneous) : ℂ :=
  signedHermitian compact (projected compact x p) (projected compact x p) /
    signedHermitian compact x x

/-- Point-line spread is the normalized norm discarded by the projection. -/
def pointLineSpread (compact : Bool) (x p : Homogeneous) : ℂ :=
  signedHermitian compact (discarded compact x p) (discarded compact x p) /
    signedHermitian compact x x

def gramDet2 (compact : Bool) (x p : Homogeneous) : ℂ :=
  signedHermitian compact x x * signedHermitian compact p p -
    signedHermitian compact x p * signedHermitian compact p x

theorem quadrance_gram_formula (compact : Bool) (x p : Homogeneous)
    (hd : PairDomain compact x p) :
    quadrance compact x p = gramDet2 compact x p /
      (signedHermitian compact x x * signedHermitian compact p p) := by
  rw [quadrance, projected_norm compact x p hd.2, gramDet2, pair_product]
  field_simp [hd.1, hd.2]

theorem pointLineSpread_eq_pairEta (compact : Bool) (x p : Homogeneous)
    (hd : PairDomain compact x p) :
    pointLineSpread compact x p = GramTriangle.pairEta compact x p := by
  rw [pointLineSpread, discarded_norm compact x p hd.2, GramTriangle.pairEta]
  rw [div_div, mul_comm]

theorem quadrance_eq_one_sub_pairEta (compact : Bool) (x p : Homogeneous)
    (hd : PairDomain compact x p) :
    quadrance compact x p = 1 - GramTriangle.pairEta compact x p := by
  rw [quadrance, projected_norm compact x p hd.2, GramTriangle.pairEta]
  field_simp [hd.1, hd.2]

/-- The two recovered readouts exhaust the normalized orthogonal decomposition. -/
theorem quadrance_add_spread (compact : Bool) (x p : Homogeneous)
    (hd : PairDomain compact x p) :
    quadrance compact x p + pointLineSpread compact x p = 1 := by
  rw [quadrance_eq_one_sub_pairEta compact x p hd,
    pointLineSpread_eq_pairEta compact x p hd]
  ring

/-- The numerator is the actual two-by-two Hermitian Gram determinant. -/
theorem gramDet2_eq_det (compact : Bool) (x p : Homogeneous) :
    gramDet2 compact x p = Matrix.det
      ![![signedHermitian compact x x, signedHermitian compact x p],
        ![signedHermitian compact p x, signedHermitian compact p p]] := by
  simp [gramDet2, Matrix.det_fin_two]

/-- Whole source statement: incidence, residual Gram norm, and mixed norm.
Only the pole's nonnull condition is needed. -/
theorem projection_and_residual_norm (compact : Bool) (x p : Homogeneous)
    (hp : signedHermitian compact p p ≠ 0) :
    signedHermitian compact (projected compact x p) p = 0 ∧
    signedHermitian compact (projected compact x p) (projected compact x p) =
      gramDet2 compact x p / signedHermitian compact p p ∧
    signedHermitian compact x (projected compact x p) =
      signedHermitian compact (projected compact x p) (projected compact x p) := by
  refine ⟨projection_incident compact x p hp, ?_, mixed_projection_norm compact x p hp⟩
  rw [projected_norm compact x p hp, gramDet2, pair_product]
  field_simp [hp]

/-- Spread vanishes exactly at the actual point-line incidence equation. -/
theorem pointLineSpread_zero_iff (compact : Bool) (x p : Homogeneous)
    (hd : PairDomain compact x p) :
    pointLineSpread compact x p = 0 ↔ signedHermitian compact x p = 0 := by
  rw [pointLineSpread_eq_pairEta compact x p hd]
  simp [GramTriangle.pairEta, div_eq_zero_iff, mul_ne_zero hd.1 hd.2]

/-- Both signed readouts are real, although they can be negative. -/
theorem readouts_star (compact : Bool) (x p : Homogeneous) :
    star (quadrance compact x p) = quadrance compact x p ∧
      star (pointLineSpread compact x p) = pointLineSpread compact x p := by
  simp only [quadrance, pointLineSpread, star_div₀, diagonal_star, and_self]

theorem pairEta_projection (compact : Bool) (x p : Homogeneous)
    (hd : PairDomain compact x p)
    (hy : signedHermitian compact (projected compact x p) (projected compact x p) ≠ 0) :
    GramTriangle.pairEta compact x (projected compact x p) = quadrance compact x p := by
  rw [GramTriangle.pairEta, mixed_projection_norm compact x p hd.2,
    ← pair_product compact (projected compact x p) (projected compact x p), quadrance]
  field_simp [hd.1, hy]

/-- The source's two projection-quadrance clauses, derived from the same
constructed projection. Nonzero projected norm already excludes the zero vector. -/
theorem projection_quadrance_identity (compact : Bool) (x p : Homogeneous)
    (hd : PairDomain compact x p)
    (hy : signedHermitian compact (projected compact x p) (projected compact x p) ≠ 0) :
    GramTriangle.pairEta compact x (projected compact x p) =
      1 - GramTriangle.pairEta compact x p ∧
    quadrance compact x (projected compact x p) = pointLineSpread compact x p := by
  constructor
  · rw [pairEta_projection compact x p hd hy, quadrance_eq_one_sub_pairEta compact x p hd]
  · rw [quadrance_eq_one_sub_pairEta compact x (projected compact x p) ⟨hd.1, hy⟩,
      pairEta_projection compact x p hd hy, quadrance_eq_one_sub_pairEta compact x p hd,
      pointLineSpread_eq_pairEta compact x p hd]
    ring

theorem pairDomain_rescaling (compact : Bool) (x p : Homogeneous)
    (hd : PairDomain compact x p) (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
    PairDomain compact (a • x) (b • p) := by
  constructor
  · rw [signedHermitian_smul]
    exact mul_ne_zero (mul_ne_zero ha (star_ne_zero.mpr ha)) hd.1
  · rw [signedHermitian_smul]
    exact mul_ne_zero (mul_ne_zero hb (star_ne_zero.mpr hb)) hd.2

/-- The projective scaling cancellation is supplied by the internally
certified factor-count route, with actual pair-domain hypotheses. -/
theorem pairEta_rescaling (compact : Bool) (x p : Homogeneous)
    (hd : PairDomain compact x p) (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
    GramTriangle.pairEta compact (a • x) (b • p) = GramTriangle.pairEta compact x p := by
  unfold GramTriangle.pairEta
  rw [← pair_product compact (a • x) (b • p), ← pair_product compact x p]
  simp only [signedHermitian_smul]
  exact (ProductSolution.projective_cancellation a b (star b) (star a)
    (signedHermitian compact x p) (signedHermitian compact p x)
    (signedHermitian compact x x) (signedHermitian compact p p)
    ha hb (star_ne_zero.mpr hb) (star_ne_zero.mpr ha) (mul_ne_zero hd.1 hd.2)).2

/-- Both recovered invariants depend only on the represented point and polar line. -/
theorem readouts_rescaling (compact : Bool) (x p : Homogeneous)
    (hd : PairDomain compact x p) (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
    quadrance compact (a • x) (b • p) = quadrance compact x p ∧
      pointLineSpread compact (a • x) (b • p) = pointLineSpread compact x p := by
  have hscaled := pairDomain_rescaling compact x p hd a b ha hb
  rw [quadrance_eq_one_sub_pairEta compact _ _ hscaled,
    quadrance_eq_one_sub_pairEta compact _ _ hd,
    pointLineSpread_eq_pairEta compact _ _ hscaled,
    pointLineSpread_eq_pairEta compact _ _ hd,
    pairEta_rescaling compact x p hd a b ha hb]
  exact ⟨rfl, rfl⟩

theorem diagonal_antiunitary (compact : Bool) (C : SignedAntiunitary compact)
    (x : Homogeneous) :
    signedHermitian compact (C.toEquiv x) (C.toEquiv x) = signedHermitian compact x x := by
  rw [C.pairing_map, diagonal_star]

theorem pairProduct_antiunitary (compact : Bool) (C : SignedAntiunitary compact)
    (x p : Homogeneous) :
    signedHermitian compact (C.toEquiv x) (C.toEquiv p) *
        signedHermitian compact (C.toEquiv p) (C.toEquiv x) =
      signedHermitian compact x p * signedHermitian compact p x := by
  rw [C.pairing_map, C.pairing_map,
    ← signedHermitian_swap compact x p, ← signedHermitian_swap compact p x]
  exact mul_comm _ _

theorem pairDomain_antiunitary (compact : Bool) (C : SignedAntiunitary compact)
    (x p : Homogeneous) (hd : PairDomain compact x p) :
    PairDomain compact (C.toEquiv x) (C.toEquiv p) := by
  simpa only [PairDomain, diagonal_antiunitary] using hd

/-- First clause of CDI's pair-invariants proposition, including its source domain. -/
theorem pairEta_antiunitary (compact : Bool) (C : SignedAntiunitary compact)
    (x p : Homogeneous) (_hd : PairDomain compact x p) :
    GramTriangle.pairEta compact (C.toEquiv x) (C.toEquiv p) =
      GramTriangle.pairEta compact x p := by
  unfold GramTriangle.pairEta
  rw [← pair_product compact (C.toEquiv x) (C.toEquiv p), ← pair_product compact x p,
    pairProduct_antiunitary, diagonal_antiunitary, diagonal_antiunitary]

/-- The exact permitted scalar inputs to the source's determinant expressions. -/
def PairPacket (ι : Type*) := (ι → ℂ) × (ι → ι → ℂ)

def pairPacket {ι : Type*} (compact : Bool) (x : ι → Homogeneous) : PairPacket ι :=
  (fun i => signedHermitian compact (x i) (x i),
    fun i j => signedHermitian compact (x i) (x j) * signedHermitian compact (x j) (x i))

theorem pairPacket_antiunitary {ι : Type*} (compact : Bool) (C : SignedAntiunitary compact)
    (x : ι → Homogeneous) :
    pairPacket compact (fun i => C.toEquiv (x i)) = pairPacket compact x := by
  apply Prod.ext
  · funext i
    exact diagonal_antiunitary compact C (x i)
  · funext i j
    exact pairProduct_antiunitary compact C (x i) (x j)

/-- Every fixed expression of the permitted packet is invariant. This rules
out hidden dependence on raw, unpaired off-diagonal entries. -/
theorem expression_antiunitary {ι : Type*} {α : Sort*}
    (compact : Bool) (C : SignedAntiunitary compact) (x : ι → Homogeneous)
    (expression : PairPacket ι → α) :
    expression (pairPacket compact (fun i => C.toEquiv (x i))) =
      expression (pairPacket compact x) := by
  rw [pairPacket_antiunitary]

/-- Second clause of CDI's pair-invariants proposition: determinants of
arbitrary finite size whose entries use only the stated paired/diagonal atoms. -/
theorem determinant_expression_antiunitary {ι n : Type*} [Fintype n] [DecidableEq n]
    (compact : Bool) (C : SignedAntiunitary compact) (x : ι → Homogeneous)
    (entries : n → n → PairPacket ι → ℂ) :
    Matrix.det (fun i j => entries i j (pairPacket compact (fun k => C.toEquiv (x k)))) =
      Matrix.det (fun i j => entries i j (pairPacket compact x)) := by
  rw [pairPacket_antiunitary]

/-- The exterior Hermitian pairing on the two displayed decomposable line
representatives, expressed as its defining two-by-two determinant. -/
def exteriorPairing (compact : Bool) (a b c d : Homogeneous) : ℂ :=
  Matrix.det ![![signedHermitian compact a c, signedHermitian compact a d],
    ![signedHermitian compact b c, signedHermitian compact b d]]

def LineDomain (compact : Bool) (a b c d : Homogeneous) : Prop :=
  gramDet2 compact a b ≠ 0 ∧ gramDet2 compact c d ≠ 0

def linePairEta (compact : Bool) (a b c d : Homogeneous) : ℂ :=
  (Complex.normSq (exteriorPairing compact a b c d) : ℂ) /
    (gramDet2 compact a b * gramDet2 compact c d)

/-- Polar-line spread is recovered by projecting between the poles uniquely
constructed by the fixed-volume Riesz equation. Incidence determines their rays. -/
def polarLineSpread (compact : Bool) (a b c d : Homogeneous) : ℂ :=
  quadrance compact (CrossPole.crossPole compact a b) (CrossPole.crossPole compact c d)

theorem pole_norm (compact : Bool) (a b : Homogeneous) :
    signedHermitian compact (CrossPole.crossPole compact a b) (CrossPole.crossPole compact a b) =
      gramDet2 compact a b := CrossPole.self_lagrange compact a b

theorem pole_pair_domain (compact : Bool) (a b c d : Homogeneous)
    (hd : LineDomain compact a b c d) :
    PairDomain compact (CrossPole.crossPole compact a b) (CrossPole.crossPole compact c d) := by
  simpa only [PairDomain, pole_norm] using hd

/-- The corrected conjugation in the mixed pole formula disappears from
the normalized squared modulus; no incorrect Riesz convention is used. -/
theorem exterior_modulus_eq_pole_modulus (compact : Bool) (a b c d : Homogeneous) :
    linePairEta compact a b c d =
      GramTriangle.pairEta compact (CrossPole.crossPole compact a b)
        (CrossPole.crossPole compact c d) := by
  unfold linePairEta GramTriangle.pairEta
  rw [CrossPole.normSq_mixed_lagrange, pole_norm, pole_norm]
  simp only [exteriorPairing, Matrix.det_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]

theorem polarLineSpread_formula (compact : Bool) (a b c d : Homogeneous)
    (hd : LineDomain compact a b c d) :
    polarLineSpread compact a b c d = 1 - linePairEta compact a b c d := by
  rw [polarLineSpread, quadrance_eq_one_sub_pairEta compact _ _
    (pole_pair_domain compact a b c d hd), exterior_modulus_eq_pole_modulus]

/-- A nonzero change of volume normalization leaves recovered polar spread fixed. -/
theorem polarLineSpread_volume_independent (compact : Bool) (a b c d : Homogeneous)
    (hd : LineDomain compact a b c d) (volumeScale : ℂ) (hscale : volumeScale ≠ 0) :
    quadrance compact (CrossPole.scaledCrossPole compact volumeScale a b)
      (CrossPole.scaledCrossPole compact volumeScale c d) = polarLineSpread compact a b c d := by
  exact (readouts_rescaling compact _ _ (pole_pair_domain compact a b c d hd)
    (star volumeScale) (star volumeScale) (star_ne_zero.mpr hscale) (star_ne_zero.mpr hscale)).1

/-- Changing either ordered spanning pair by an invertible two-by-two matrix
does not change the recovered line spread. All determinant domains are explicit. -/
theorem polarLineSpread_basis_change (compact : Bool) (a b c d : Homogeneous)
    (hd : LineDomain compact a b c d) (M N : Matrix (Fin 2) (Fin 2) ℂ)
    (hM : M.det ≠ 0) (hN : N.det ≠ 0) :
    polarLineSpread compact
      (M 0 0 • a + M 1 0 • b) (M 0 1 • a + M 1 1 • b)
      (N 0 0 • c + N 1 0 • d) (N 0 1 • c + N 1 1 • d) =
      polarLineSpread compact a b c d := by
  unfold polarLineSpread
  rw [CrossPole.input_covariance, CrossPole.input_covariance]
  exact (readouts_rescaling compact _ _ (pole_pair_domain compact a b c d hd)
    (star M.det) (star N.det) (star_ne_zero.mpr hM) (star_ne_zero.mpr hN)).1

end Concise.QuadranceSpread
