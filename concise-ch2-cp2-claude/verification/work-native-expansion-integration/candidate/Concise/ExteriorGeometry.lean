import Concise.QuadranceSpread
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.Tactic.Module
import Mathlib.LinearAlgebra.Projectivization.Subspace
import Mathlib.LinearAlgebra.Determinant

/-!
Actual exterior-square geometry for CDI 4267–4465, using the
first-slot-linear signed Hermitian form and the corrected pole orientation.
The carrier is the actual three-dimensional homogeneous carrier, for both signs.
The five propositions in CDI's exterior-packet section are treated in that signed
context. The broader wording of corollary 4447 is instantiated for these carriers;
no classification or change-of-basis transfer for arbitrary Hermitian spaces is
asserted. Actual projective quotients and all nonzero alternating volume forms
are included. These are geometric Lean proofs, not arithmetic ProofMember codes.
-/
noncomputable section

namespace Concise.ExteriorGeometry

open Matrix
open Concise.HermitianCycles

abbrev Wedge2 := ⋀[ℂ]^2 Homogeneous

/-- An actual element of the exterior square, not a scalar minor. -/
def wedge (a b : Homogeneous) : Wedge2 := exteriorPower.ιMulti ℂ 2 ![a, b]

/-- The coordinate cross product as a two-variable alternating map. -/
def crossAlternating : Homogeneous [⋀^Fin 2]→ₗ[ℂ] Homogeneous where
  toFun v := crossProduct (v 0) (v 1)
  map_update_add' := by
    intro _ v i x y
    fin_cases i <;> simp [Function.update, map_add]
  map_update_smul' := by
    intro _ v i c x
    fin_cases i <;> simp [Function.update, map_smul]
  map_eq_zero_of_eq' := by
    intro v i j hij hne
    fin_cases i <;> fin_cases j <;> simp_all [cross_self]

/-- The universal property makes this a well-defined linear map on the quotient
exterior space; it is not a choice of decomposable representatives. -/
def crossLift : Wedge2 →ₗ[ℂ] Homogeneous :=
  exteriorPower.alternatingMapLinearEquiv crossAlternating

@[simp] theorem crossLift_wedge (a b : Homogeneous) :
    crossLift (wedge a b) = CrossPole.alternatingProduct a b := by
  simp [crossLift, wedge, crossAlternating, CrossPole.alternatingProduct_eq_crossProduct]

theorem wedge_add_left (a b c : Homogeneous) :
    wedge (a + b) c = wedge a c + wedge b c := by
  exact (exteriorPower.ιMulti ℂ 2).map_vecCons_add ![c] a b

theorem wedge_smul_left (r : ℂ) (a b : Homogeneous) :
    wedge (r • a) b = r • wedge a b := by
  exact (exteriorPower.ιMulti ℂ 2).map_vecCons_smul ![b] r a

theorem wedge_swap (a b : Homogeneous) : wedge b a = -wedge a b := by
  have h := (exteriorPower.ιMulti ℂ 2).map_swap ![a, b] (i := 0) (j := 1) (by decide)
  have heq : (![a, b] : Fin 2 → Homogeneous) ∘ Equiv.swap 0 1 = ![b, a] := by
    ext i
    fin_cases i <;> simp
  rw [heq] at h
  exact h

theorem wedge_add_right (a b c : Homogeneous) :
    wedge a (b + c) = wedge a b + wedge a c := by
  rw [wedge_swap (b + c) a, wedge_add_left, neg_add, ← wedge_swap b a, ← wedge_swap c a]

theorem wedge_smul_right (r : ℂ) (a b : Homogeneous) :
    wedge a (r • b) = r • wedge a b := by
  rw [wedge_swap (r • b) a, wedge_smul_left, ← smul_neg, ← wedge_swap b a]

theorem wedge_self (a : Homogeneous) : wedge a a = 0 := by
  exact (exteriorPower.ιMulti ℂ 2).map_eq_zero_of_eq ![a, a] (i := 0) (j := 1) rfl (by decide)

def e0 : Homogeneous := ![1, 0, 0]
def e1 : Homogeneous := ![0, 1, 0]
def e2 : Homogeneous := ![0, 0, 1]

theorem vector_expansion (x : Homogeneous) :
    x = x 0 • e0 + x 1 • e1 + x 2 • e2 := by
  ext i
  fin_cases i <;> simp [e0, e1, e2]

theorem wedge_expansion (a b : Homogeneous) :
    wedge a b =
      (a 1 * b 2 - a 2 * b 1) • wedge e1 e2 +
      (a 2 * b 0 - a 0 * b 2) • wedge e2 e0 +
      (a 0 * b 1 - a 1 * b 0) • wedge e0 e1 := by
  conv_lhs => rw [vector_expansion a, vector_expansion b]
  simp only [wedge_add_left, wedge_add_right, wedge_smul_left, wedge_smul_right,
    wedge_self, smul_zero, zero_add, add_zero,
    wedge_swap e0 e1, wedge_swap e2 e0, wedge_swap e1 e2, smul_neg]
  module

/-- An explicit inverse, using the three coordinate two-wedges. -/
def fromCross : Homogeneous →ₗ[ℂ] Wedge2 where
  toFun x := x 0 • wedge e1 e2 + x 1 • wedge e2 e0 + x 2 • wedge e0 e1
  map_add' x y := by simp only [Pi.add_apply, add_smul]; abel
  map_smul' r x := by simp [smul_add, smul_smul]

theorem fromCross_crossLift : fromCross.comp crossLift = LinearMap.id := by
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv]
  change fromCross (crossLift (wedge (v 0) (v 1))) = wedge (v 0) (v 1)
  rw [crossLift_wedge]
  exact (wedge_expansion (v 0) (v 1)).symm

theorem crossLift_fromCross (x : Homogeneous) : crossLift (fromCross x) = x := by
  change crossLift (x 0 • wedge e1 e2 + x 1 • wedge e2 e0 + x 2 • wedge e0 e1) = x
  simp only [map_add, map_smul, crossLift_wedge]
  ext i
  fin_cases i <;> simp [CrossPole.alternatingProduct, e0, e1, e2]

/-- Actual linear equivalence between the exterior square and the 3D carrier. -/
def crossEquiv : Wedge2 ≃ₗ[ℂ] Homogeneous :=
  { crossLift with
    invFun := fromCross
    left_inv := fun u => congrArg (fun f : Wedge2 →ₗ[ℂ] Wedge2 => f u) fromCross_crossLift
    right_inv := crossLift_fromCross }

/-- Pullback to the actual exterior square. The decomposable formula below
identifies this sesquilinear form with the manuscript's induced exterior form. -/
def exteriorHermitian (compact : Bool) (u v : Wedge2) : ℂ :=
  signedHermitian compact (crossLift u) (crossLift v)

/-- Signed conjugation sends actual exterior vectors to the Hermitian dual pole.
This is conjugate-linear, matching the corrected Riesz convention. -/
def pole (compact : Bool) (u : Wedge2) : Homogeneous :=
  let c := crossLift u
  let s : ℂ := if compact then 1 else -1
  ![star (c 0), s * star (c 1), s * star (c 2)]

@[simp] theorem pole_wedge (compact : Bool) (a b : Homogeneous) :
    pole compact (wedge a b) = CrossPole.crossPole compact a b := by
  simp only [pole, crossLift_wedge, CrossPole.crossPole]

theorem pole_pairing (compact : Bool) (u v : Wedge2) :
    signedHermitian compact (pole compact u) (pole compact v) =
      star (exteriorHermitian compact u v) := by
  cases compact <;> simp [pole, exteriorHermitian, signedHermitian]

theorem exteriorHermitian_decomposable (compact : Bool) (a b c d : Homogeneous) :
    exteriorHermitian compact (wedge a b) (wedge c d) =
      QuadranceSpread.exteriorPairing compact a b c d := by
  have h := CrossPole.mixed_lagrange compact a b c d
  rw [← pole_wedge, ← pole_wedge, pole_pairing] at h
  apply star_injective
  simpa only [QuadranceSpread.exteriorPairing, Matrix.det_fin_two,
    Matrix.cons_val_zero, Matrix.cons_val_one] using h

/-- Actual sesquilinearity in the two exterior variables. -/
theorem exteriorHermitian_smul (compact : Bool) (a b : ℂ) (u v : Wedge2) :
    exteriorHermitian compact (a • u) (b • v) =
      a * star b * exteriorHermitian compact u v := by
  simp only [exteriorHermitian, map_smul, signedHermitian_smul]

theorem exteriorHermitian_add_left (compact : Bool) (u v w : Wedge2) :
    exteriorHermitian compact (u + v) w =
      exteriorHermitian compact u w + exteriorHermitian compact v w := by
  simp only [exteriorHermitian, map_add]
  cases compact <;> simp [signedHermitian, add_mul] <;> ring

theorem exteriorHermitian_swap (compact : Bool) (u v : Wedge2) :
    exteriorHermitian compact v u = star (exteriorHermitian compact u v) :=
  signedHermitian_swap compact (crossLift u) (crossLift v)

theorem exteriorHermitian_add_right (compact : Bool) (u v w : Wedge2) :
    exteriorHermitian compact u (v + w) =
      exteriorHermitian compact u v + exteriorHermitian compact u w := by
  rw [exteriorHermitian_swap, exteriorHermitian_add_left, star_add,
    ← exteriorHermitian_swap, ← exteriorHermitian_swap]

/-- The induced form as an actual first-slot-linear, second-slot-antilinear map. -/
def exteriorForm (compact : Bool) : Wedge2 →ₗ[ℂ] Wedge2 →ₗ⋆[ℂ] ℂ where
  toFun u :=
    { toFun := exteriorHermitian compact u
      map_add' := exteriorHermitian_add_right compact u
      map_smul' := fun r v => by
        simpa using exteriorHermitian_smul compact 1 r u v }
  map_add' u v := by
    ext w
    exact exteriorHermitian_add_left compact u v w
  map_smul' r u := by
    ext v
    simpa using exteriorHermitian_smul compact r 1 u v

/-- Agreement on decomposable pairs determines the whole sesquilinear form. -/
theorem exteriorForm_unique (compact : Bool)
    (H : Wedge2 →ₗ[ℂ] Wedge2 →ₗ⋆[ℂ] ℂ)
    (h : ∀ a b c d : Homogeneous,
      H (wedge a b) (wedge c d) = QuadranceSpread.exteriorPairing compact a b c d) :
    H = exteriorForm compact := by
  apply LinearMap.ext_on_range (exteriorPower.ιMulti_span ℂ 2 Homogeneous)
  intro u
  apply LinearMap.ext_on_range (exteriorPower.ιMulti_span ℂ 2 Homogeneous)
  intro v
  have hu : u = ![u 0, u 1] := by ext i; fin_cases i <;> rfl
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hu, hv]
  change H (wedge (u 0) (u 1)) (wedge (v 0) (v 1)) =
    exteriorHermitian compact (wedge (u 0) (u 1)) (wedge (v 0) (v 1))
  rw [h, exteriorHermitian_decomposable]

/-- The induced signed form is nondegenerate on the whole exterior square. -/
theorem exteriorHermitian_nondegenerate (compact : Bool) (u v : Wedge2)
    (h : ∀ w, exteriorHermitian compact w u = exteriorHermitian compact w v) : u = v := by
  apply crossEquiv.injective
  apply CrossPole.right_nondegenerate compact
  intro x
  obtain ⟨w, rfl⟩ := crossEquiv.surjective x
  exact h w

theorem exterior_diagonal_star (compact : Bool) (u : Wedge2) :
    star (exteriorHermitian compact u u) = exteriorHermitian compact u u :=
  (exteriorHermitian_swap compact u u).symm

theorem pole_add (compact : Bool) (u v : Wedge2) :
    pole compact (u + v) = pole compact u + pole compact v := by
  cases compact <;> ext i <;> fin_cases i <;> simp [pole, map_add, mul_add]

theorem pole_smul (compact : Bool) (a : ℂ) (u : Wedge2) :
    pole compact (a • u) = star a • pole compact u := by
  cases compact <;> ext i <;> fin_cases i <;> simp [pole, map_smul, StarMul.star_mul] <;> ring

theorem pole_fromCross_pole (compact : Bool) (u : Wedge2) :
    pole compact (fromCross (pole compact u)) = crossLift u := by
  cases compact <;> ext i <;> fin_cases i <;>
    simp [pole, crossLift_fromCross]

/-- The actual pole map is injective (and conjugate-linear, not complex-linear). -/
theorem pole_injective (compact : Bool) : Function.Injective (pole compact) := by
  intro u v huv
  apply crossEquiv.injective
  have h := congrArg (fun x => pole compact (fromCross x)) huv
  simpa only [pole_fromCross_pole] using h

/-- Every carrier vector has a well-defined actual exterior preimage. -/
theorem pole_surjective (compact : Bool) : Function.Surjective (pole compact) := by
  intro x
  let s : ℂ := if compact then 1 else -1
  refine ⟨fromCross ![star (x 0), s * star (x 1), s * star (x 2)], ?_⟩
  cases compact <;> ext i <;> fin_cases i <;> simp [pole, s, crossLift_fromCross]

/-- The Hermitian pole identification is an actual conjugate-linear equivalence. -/
def poleEquiv (compact : Bool) : Wedge2 ≃ₗ⋆[ℂ] Homogeneous :=
  LinearEquiv.ofBijective
    { toFun := pole compact
      map_add' := pole_add compact
      map_smul' := fun r u => by simpa using pole_smul compact r u }
    ⟨pole_injective compact, pole_surjective compact⟩

/-- Nondegenerate lines are represented by non-null exterior vectors. -/
def ExteriorDomain (compact : Bool) (u v : Wedge2) : Prop :=
  exteriorHermitian compact u u ≠ 0 ∧ exteriorHermitian compact v v ≠ 0

/-- The normalized modulus is now a function of actual exterior vectors. -/
def exteriorEta (compact : Bool) (u v : Wedge2) : ℂ :=
  (Complex.normSq (exteriorHermitian compact u v) : ℂ) /
    (exteriorHermitian compact u u * exteriorHermitian compact v v)

theorem exteriorEta_decomposable (compact : Bool) (a b c d : Homogeneous) :
    exteriorEta compact (wedge a b) (wedge c d) =
      QuadranceSpread.linePairEta compact a b c d := by
  simp only [exteriorEta, exteriorHermitian_decomposable, QuadranceSpread.linePairEta,
    QuadranceSpread.exteriorPairing, QuadranceSpread.gramDet2, Matrix.det_fin_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]

theorem exteriorDomain_decomposable (compact : Bool) (a b c d : Homogeneous) :
    ExteriorDomain compact (wedge a b) (wedge c d) ↔
      QuadranceSpread.LineDomain compact a b c d := by
  simp only [ExteriorDomain, exteriorHermitian_decomposable, QuadranceSpread.LineDomain,
    QuadranceSpread.exteriorPairing, QuadranceSpread.gramDet2, Matrix.det_fin_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Exact exterior/polar equality on the actual exterior space, for both signs. -/
theorem exteriorEta_eq_pole_pairEta (compact : Bool) (u v : Wedge2) :
    exteriorEta compact u v = GramTriangle.pairEta compact (pole compact u) (pole compact v) := by
  unfold exteriorEta GramTriangle.pairEta
  rw [pole_pairing, pole_pairing, pole_pairing, exterior_diagonal_star, exterior_diagonal_star]
  simp

theorem pole_domain (compact : Bool) (u v : Wedge2)
    (hd : ExteriorDomain compact u v) :
    QuadranceSpread.PairDomain compact (pole compact u) (pole compact v) := by
  simpa only [QuadranceSpread.PairDomain, pole_pairing, exterior_diagonal_star] using hd

/-- Both nonzero exterior representative scalings cancel. This is the exact
projective well-definedness needed for the normalized exterior line-pair modulus. -/
theorem exteriorEta_rescaling (compact : Bool) (u v : Wedge2)
    (hd : ExteriorDomain compact u v) (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
    exteriorEta compact (a • u) (b • v) = exteriorEta compact u v := by
  rw [exteriorEta_eq_pole_pairEta, exteriorEta_eq_pole_pairEta, pole_smul, pole_smul]
  exact QuadranceSpread.pairEta_rescaling compact _ _ (pole_domain compact u v hd)
    (star a) (star b) (star_ne_zero.mpr ha) (star_ne_zero.mpr hb)

/-- Exterior determinant quadrance is the algebraic polar spread, with both
nonzero self-pairings retained. -/
theorem exterior_quadrance_eq_polar_spread (compact : Bool) (u v : Wedge2)
    (hd : ExteriorDomain compact u v) :
    1 - exteriorEta compact u v =
      QuadranceSpread.quadrance compact (pole compact u) (pole compact v) := by
  rw [QuadranceSpread.quadrance_eq_one_sub_pairEta compact _ _ (pole_domain compact u v hd),
    exteriorEta_eq_pole_pairEta]

/-- The chosen nonzero volume normalization cancels on the polar side. -/
theorem exterior_quadrance_eq_scaled_polar_spread (compact : Bool) (u v : Wedge2)
    (hd : ExteriorDomain compact u v) (volumeScale : ℂ) (hscale : volumeScale ≠ 0) :
    1 - exteriorEta compact u v =
      QuadranceSpread.quadrance compact (star volumeScale • pole compact u)
        (star volumeScale • pole compact v) := by
  rw [(QuadranceSpread.readouts_rescaling compact _ _ (pole_domain compact u v hd)
    (star volumeScale) (star volumeScale) (star_ne_zero.mpr hscale) (star_ne_zero.mpr hscale)).1]
  exact exterior_quadrance_eq_polar_spread compact u v hd

/-- On decomposable exterior elements the pole is the unique corrected Riesz
witness, so the map is geometrically tied to the input two-plane. -/
theorem pole_decomposable_riesz (compact : Bool) (a b x : Homogeneous) :
    signedHermitian compact x (pole compact (wedge a b)) = Matrix.det ![a, b, x] := by
  rw [pole_wedge]
  exact CrossPole.corrected_riesz compact a b x

theorem pole_decomposable_incidence (compact : Bool) (a b : Homogeneous) :
    signedHermitian compact a (pole compact (wedge a b)) = 0 ∧
      signedHermitian compact b (pole compact (wedge a b)) = 0 := by
  rw [pole_wedge]
  exact ⟨CrossPole.incident_left compact a b, CrossPole.incident_right compact a b⟩

theorem pole_decomposable_nonzero (compact : Bool) (a b : Homogeneous) :
    pole compact (wedge a b) ≠ 0 ↔ LinearIndependent ℂ ![a, b] := by
  rw [pole_wedge]
  exact CrossPole.crossPole_ne_zero_iff compact a b

/-- The actual linear functional whose kernel is the Hermitian polar plane. -/
def polarFunctional (compact : Bool) (p : Homogeneous) : Homogeneous →ₗ[ℂ] ℂ where
  toFun x := signedHermitian compact x p
  map_add' x y := by
    cases compact <;> simp [signedHermitian, add_mul] <;> ring
  map_smul' r x := by
    simpa using QuadranceSpread.pairing_smul_left compact r x p

/-- Equality of actual homogeneous subspaces identifies the represented
nondegenerate projective line with the Hermitian polar of its pole. No quotient
of scalar formulas is substituted for the represented plane. -/
theorem representedPlane_eq_polarKernel (compact : Bool) (a b : Homogeneous)
    (hn : QuadranceSpread.gramDet2 compact a b ≠ 0) :
    Submodule.span ℂ ({a, b} : Set Homogeneous) =
      LinearMap.ker (polarFunctional compact (pole compact (wedge a b))) := by
  let p := pole compact (wedge a b)
  have hp : signedHermitian compact p p ≠ 0 := by
    simpa only [p, pole_wedge, QuadranceSpread.pole_norm] using hn
  have hdet : Matrix.det ![a, b, p] ≠ 0 := by
    intro hz
    apply hp
    change signedHermitian compact p (pole compact (wedge a b)) = 0
    rw [pole_decomposable_riesz, hz]
  have hind : LinearIndependent ℂ ![a, b, p] :=
    Matrix.linearIndependent_rows_of_det_ne_zero hdet
  have hcard : Fintype.card (Fin 3) = Module.finrank ℂ Homogeneous := by
    simp [Homogeneous]
  let B : Module.Basis (Fin 3) ℂ Homogeneous :=
    basisOfLinearIndependentOfCardEqFinrank hind hcard
  have hB (i : Fin 3) : B i = (![a, b, p] : Fin 3 → Homogeneous) i := by
    simp [B]
  have ha : polarFunctional compact p a = 0 :=
    (pole_decomposable_incidence compact a b).1
  have hb : polarFunctional compact p b = 0 :=
    (pole_decomposable_incidence compact a b).2
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hb
  · intro x hx
    change polarFunctional compact p x = 0 at hx
    have hdecomp : B.repr x 0 • a + B.repr x 1 • b + B.repr x 2 • p = x := by
      simpa only [Fin.sum_univ_three, hB, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two] using B.sum_repr x
    have heq := congrArg (polarFunctional compact p) hdecomp
    have hz : B.repr x 2 * signedHermitian compact p p = 0 := by
      simpa only [map_add, map_smul, ha, hb, hx, smul_eq_mul, mul_zero, zero_add] using heq
    have hc : B.repr x 2 = 0 := (mul_eq_zero.mp hz).resolve_right hp
    rw [hc, zero_smul, add_zero] at hdecomp
    rw [← hdecomp]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

/-- CDI 4281–4289: the exterior self-pairing is the actual two-point Gram
minor. The identity holds even when either input is zero or dependent. -/
theorem exterior_determinant_identity (compact : Bool) (a b : Homogeneous) :
    exteriorHermitian compact (wedge a b) (wedge a b) =
      signedHermitian compact a a * signedHermitian compact b b -
        (Complex.normSq (signedHermitian compact a b) : ℂ) := by
  rw [exteriorHermitian_decomposable]
  simp only [QuadranceSpread.exteriorPairing, Matrix.det_fin_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, QuadranceSpread.pair_product]

/-- CDI 4343–4354 mixed determinant formula, on genuine exterior vectors. -/
theorem mixed_determinant_formula (compact : Bool) (a b c d : Homogeneous) :
    exteriorHermitian compact (wedge a b) (wedge c d) =
      signedHermitian compact a c * signedHermitian compact b d -
        signedHermitian compact a d * signedHermitian compact b c := by
  rw [exteriorHermitian_decomposable]
  simp [QuadranceSpread.exteriorPairing, Matrix.det_fin_two]

/-- The consequence in the mixed-minor proposition is a formula for the actual
exterior modulus, with the full source denominator domain displayed. -/
theorem exteriorEta_minor_formula (compact : Bool) (a b c d : Homogeneous)
    (_hd : QuadranceSpread.LineDomain compact a b c d) :
    exteriorEta compact (wedge a b) (wedge c d) =
      (Complex.normSq (signedHermitian compact a c * signedHermitian compact b d -
        signedHermitian compact a d * signedHermitian compact b c) : ℂ) /
      (QuadranceSpread.gramDet2 compact a b * QuadranceSpread.gramDet2 compact c d) := by
  rw [exteriorEta_decomposable]
  simp [QuadranceSpread.linePairEta, QuadranceSpread.exteriorPairing, Matrix.det_fin_two]

/-- CDI 4401–4422: the vertex formula requires just the two nonzero side norms. Individual
point norms and the three-by-three Gram determinant need not be nonzero. -/
theorem vertex_exterior_formula (compact : Bool) (a b c : Homogeneous)
    (hd : QuadranceSpread.LineDomain compact a b b c) :
    exteriorEta compact (wedge a b) (wedge b c) =
      (Complex.normSq (signedHermitian compact a b * signedHermitian compact b c -
        signedHermitian compact b b * signedHermitian compact a c) : ℂ) /
      (QuadranceSpread.gramDet2 compact a b * QuadranceSpread.gramDet2 compact b c) := by
  rw [exteriorEta_minor_formula compact a b b c hd]
  rw [mul_comm (signedHermitian compact a c) (signedHermitian compact b b)]

/-- The functorial map is Mathlib's actual exterior-square linear map. -/
def exteriorMap (g : Homogeneous →ₗ[ℂ] Homogeneous) : Wedge2 →ₗ[ℂ] Wedge2 :=
  exteriorPower.map 2 g

@[simp] theorem exteriorMap_wedge (g : Homogeneous →ₗ[ℂ] Homogeneous) (a b : Homogeneous) :
    exteriorMap g (wedge a b) = wedge (g a) (g b) := by
  simp only [exteriorMap, wedge, exteriorPower.map_apply_ιMulti]
  congr 1
  ext i
  fin_cases i <;> rfl

/-- CDI 4360–4371: unitary covariance extends to all exterior vectors by uniqueness of
the induced sesquilinear form; it is not restricted to decomposable inputs. -/
theorem exteriorHermitian_map (compact : Bool) (g : Homogeneous →ₗ[ℂ] Homogeneous)
    (hg : ∀ x y, signedHermitian compact (g x) (g y) = signedHermitian compact x y)
    (u v : Wedge2) :
    exteriorHermitian compact (exteriorMap g u) (exteriorMap g v) =
      exteriorHermitian compact u v := by
  have heq := exteriorForm_unique compact
    (((exteriorForm compact).comp (exteriorMap g)).compl₂ (exteriorMap g)) (by
      intro a b c d
      change exteriorHermitian compact (exteriorMap g (wedge a b))
        (exteriorMap g (wedge c d)) = _
      rw [exteriorMap_wedge, exteriorMap_wedge, exteriorHermitian_decomposable]
      simp only [QuadranceSpread.exteriorPairing, hg])
  exact congrArg (fun H : Wedge2 →ₗ[ℂ] Wedge2 →ₗ⋆[ℂ] ℂ => H u v) heq

theorem exterior_packet_map (compact : Bool) (g : Homogeneous →ₗ[ℂ] Homogeneous)
    (hg : ∀ x y, signedHermitian compact (g x) (g y) = signedHermitian compact x y)
    (u v : Wedge2) (hd : ExteriorDomain compact u v) :
    ExteriorDomain compact (exteriorMap g u) (exteriorMap g v) ∧
      exteriorEta compact (exteriorMap g u) (exteriorMap g v) = exteriorEta compact u v ∧
      1 - exteriorEta compact (exteriorMap g u) (exteriorMap g v) = 1 - exteriorEta compact u v := by
  constructor
  · simpa only [ExteriorDomain, exteriorHermitian_map compact g hg] using hd
  · constructor <;> simp only [exteriorEta, exteriorHermitian_map compact g hg]

/-- A volume form is an actual alternating trilinear map, not an independent
normalization scalar supplied as a substitute for one. -/
abbrev VolumeForm := Homogeneous [⋀^Fin 3]→ₗ[ℂ] ℂ

def standardVolume : VolumeForm := (Pi.basisFun ℂ (Fin 3)).det

def volumeCoefficient (ν : VolumeForm) : ℂ := ν (Pi.basisFun ℂ (Fin 3))

@[simp] theorem standardVolume_apply (v : Fin 3 → Homogeneous) :
    standardVolume v = Matrix.det v := Pi.basisFun_det_apply v

/-- Classification of every actual volume form by its unique normalization. -/
theorem volume_classification (ν : VolumeForm) :
    ν = volumeCoefficient ν • standardVolume :=
  ν.eq_smul_basis_det (Pi.basisFun ℂ (Fin 3))

theorem volumeCoefficient_nonzero (ν : VolumeForm) (hν : ν ≠ 0) :
    volumeCoefficient ν ≠ 0 :=
  (ν.map_basis_ne_zero_iff (Pi.basisFun ℂ (Fin 3))).mpr hν

theorem volume_normalization_unique (ν : VolumeForm) :
    ∃! c : ℂ, ν = c • standardVolume := by
  refine ⟨volumeCoefficient ν, volume_classification ν, ?_⟩
  intro c hc
  have h := congrArg (fun f : VolumeForm => f (Pi.basisFun ℂ (Fin 3))) hc
  simpa only [volumeCoefficient, AlternatingMap.smul_apply, standardVolume,
    Module.Basis.det_self, smul_eq_mul, mul_one] using h.symm

/-- The actual volume form determines its Riesz pole on the exterior square. -/
def volumePole (compact : Bool) (ν : VolumeForm) (u : Wedge2) : Homogeneous :=
  star (volumeCoefficient ν) • pole compact u

theorem volumePole_riesz (compact : Bool) (ν : VolumeForm) (a b x : Homogeneous) :
    signedHermitian compact x (volumePole compact ν (wedge a b)) = ν ![a, b, x] := by
  rw [volumePole, QuadranceSpread.pairing_smul_right, star_star, pole_decomposable_riesz]
  conv_rhs => rw [volume_classification ν]
  simp only [AlternatingMap.smul_apply, standardVolume_apply, smul_eq_mul]

/-- The normalization statement now quantifies over every nonzero volume form. -/
theorem arbitrary_volume_modulus (compact : Bool) (ν : VolumeForm) (hν : ν ≠ 0)
    (u v : Wedge2) (hd : ExteriorDomain compact u v) :
    GramTriangle.pairEta compact (volumePole compact ν u) (volumePole compact ν v) =
      exteriorEta compact u v := by
  rw [volumePole, volumePole, QuadranceSpread.pairEta_rescaling compact _ _
    (pole_domain compact u v hd) _ _
    (star_ne_zero.mpr (volumeCoefficient_nonzero ν hν))
    (star_ne_zero.mpr (volumeCoefficient_nonzero ν hν))]
  exact (exteriorEta_eq_pole_pairEta compact u v).symm

theorem arbitrary_volume_quadrance (compact : Bool) (ν : VolumeForm) (hν : ν ≠ 0)
    (u v : Wedge2) (hd : ExteriorDomain compact u v) :
    QuadranceSpread.quadrance compact (volumePole compact ν u) (volumePole compact ν v) =
      1 - exteriorEta compact u v :=
  (exterior_quadrance_eq_scaled_polar_spread compact u v hd (volumeCoefficient ν)
    (volumeCoefficient_nonzero ν hν)).symm

/-- Equal Hermitian polar kernels determine the same ray. The first pole must
be non-null; the second must be nonzero. -/
theorem equal_polar_kernels_smul (compact : Bool) (p q : Homogeneous)
    (hp : signedHermitian compact p p ≠ 0) (hq : q ≠ 0)
    (hk : LinearMap.ker (polarFunctional compact p) =
      LinearMap.ker (polarFunctional compact q)) :
    ∃ r : ℂ, r ≠ 0 ∧ q = r • p := by
  let r := star (signedHermitian compact p q / signedHermitian compact p p)
  have heq : q = r • p := by
    apply CrossPole.right_nondegenerate compact
    intro x
    have hx : QuadranceSpread.projected compact x p ∈
        LinearMap.ker (polarFunctional compact p) :=
      QuadranceSpread.projection_incident compact x p hp
    rw [hk] at hx
    change signedHermitian compact (QuadranceSpread.projected compact x p) q = 0 at hx
    rw [QuadranceSpread.projected, QuadranceSpread.pairing_sub_left,
      QuadranceSpread.pairing_smul_left] at hx
    rw [QuadranceSpread.pairing_smul_right]
    change signedHermitian compact x q =
      star (star (signedHermitian compact p q / signedHermitian compact p p)) *
        signedHermitian compact x p
    rw [star_star, sub_eq_zero.mp hx]
    ring
  refine ⟨r, ?_, heq⟩
  intro hr
  apply hq
  simpa [hr] using heq

/-- Equal nondegenerate represented planes have proportional actual wedges.
No chosen basis-change coefficients are assumed. -/
theorem wedge_smul_of_span_eq (compact : Bool) (a b c d : Homogeneous)
    (hab : QuadranceSpread.gramDet2 compact a b ≠ 0)
    (hcd : QuadranceSpread.gramDet2 compact c d ≠ 0)
    (hspan : Submodule.span ℂ ({a, b} : Set Homogeneous) =
      Submodule.span ℂ ({c, d} : Set Homogeneous)) :
    ∃ r : ℂ, r ≠ 0 ∧ wedge c d = r • wedge a b := by
  have hp : signedHermitian compact (pole compact (wedge a b))
      (pole compact (wedge a b)) ≠ 0 := by
    simpa only [pole_wedge, QuadranceSpread.pole_norm] using hab
  have hq : pole compact (wedge c d) ≠ 0 := by
    intro hzero
    have hn : signedHermitian compact (pole compact (wedge c d))
        (pole compact (wedge c d)) ≠ 0 := by
      simpa only [pole_wedge, QuadranceSpread.pole_norm] using hcd
    apply hn
    simp [hzero, signedHermitian]
  have hk : LinearMap.ker (polarFunctional compact (pole compact (wedge a b))) =
      LinearMap.ker (polarFunctional compact (pole compact (wedge c d))) :=
    (representedPlane_eq_polarKernel compact a b hab).symm.trans
      (hspan.trans (representedPlane_eq_polarKernel compact c d hcd))
  obtain ⟨r, hr, heq⟩ := equal_polar_kernels_smul compact _ _ hp hq hk
  refine ⟨star r, star_ne_zero.mpr hr, ?_⟩
  apply pole_injective compact
  rw [pole_smul, star_star]
  exact heq

/-- CDI 4320–4324: projective descent from equality of the two represented planes.
Both original and replacement line packets retain exactly their nonzero
exterior-norm domains. -/
theorem exteriorEta_span_invariant (compact : Bool)
    (a b c d a' b' c' d' : Homogeneous)
    (hd : QuadranceSpread.LineDomain compact a b c d)
    (hd' : QuadranceSpread.LineDomain compact a' b' c' d')
    (hfirst : Submodule.span ℂ ({a, b} : Set Homogeneous) =
      Submodule.span ℂ ({a', b'} : Set Homogeneous))
    (hsecond : Submodule.span ℂ ({c, d} : Set Homogeneous) =
      Submodule.span ℂ ({c', d'} : Set Homogeneous)) :
    exteriorEta compact (wedge a' b') (wedge c' d') =
      exteriorEta compact (wedge a b) (wedge c d) := by
  obtain ⟨r, hr, h1⟩ := wedge_smul_of_span_eq compact a b a' b' hd.1 hd'.1 hfirst
  obtain ⟨s, hs, h2⟩ := wedge_smul_of_span_eq compact c d c' d' hd.2 hd'.2 hsecond
  rw [h1, h2]
  exact exteriorEta_rescaling compact _ _
    ((exteriorDomain_decomposable compact a b c d).mpr hd) r s hr hs

/-- The same descent stated on Mathlib's actual projective subspaces. -/
theorem exteriorEta_projective_subspace_invariant (compact : Bool)
    (a b c d a' b' c' d' : Homogeneous)
    (hd : QuadranceSpread.LineDomain compact a b c d)
    (hd' : QuadranceSpread.LineDomain compact a' b' c' d')
    (hfirst : (Submodule.span ℂ ({a, b} : Set Homogeneous)).projectivization =
      (Submodule.span ℂ ({a', b'} : Set Homogeneous)).projectivization)
    (hsecond : (Submodule.span ℂ ({c, d} : Set Homogeneous)).projectivization =
      (Submodule.span ℂ ({c', d'} : Set Homogeneous)).projectivization) :
    exteriorEta compact (wedge a' b') (wedge c' d') =
      exteriorEta compact (wedge a b) (wedge c d) :=
  exteriorEta_span_invariant compact a b c d a' b' c' d' hd hd'
    (Submodule.projectivization.injective hfirst) (Submodule.projectivization.injective hsecond)

abbrev ExteriorRay := Projectivization ℂ Wedge2
abbrev PolarRay := Projectivization ℂ Homogeneous

/-- Independence is precisely the nonzero condition for an actual join wedge. -/
theorem wedge_nonzero_iff (a b : Homogeneous) :
    wedge a b ≠ 0 ↔ LinearIndependent ℂ ![a, b] := by
  constructor
  · intro h
    exact (pole_decomposable_nonzero true a b).mp ((poleEquiv true).map_ne_zero_iff.mpr h)
  · intro h
    exact (poleEquiv true).map_ne_zero_iff.mp ((pole_decomposable_nonzero true a b).mpr h)

/-- The actual projective exterior point representing an independent spanning pair. -/
def lineRay (a b : Homogeneous) (hab : LinearIndependent ℂ ![a, b]) : ExteriorRay :=
  Projectivization.mk ℂ (wedge a b) ((wedge_nonzero_iff a b).mpr hab)

/-- Actual projectivization of the conjugate-linear Hermitian pole equivalence. -/
def projectivePoleEquiv (compact : Bool) : ExteriorRay ≃ PolarRay where
  toFun := Projectivization.map (poleEquiv compact).toLinearMap (poleEquiv compact).injective
  invFun := Projectivization.map (poleEquiv compact).symm.toLinearMap
    (poleEquiv compact).symm.injective
  left_inv := by
    intro x
    induction x using Projectivization.ind with
    | h u hu =>
      simp only [Projectivization.map_mk, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  right_inv := by
    intro x
    induction x using Projectivization.ind with
    | h u hu =>
      simp only [Projectivization.map_mk, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]

/-- Representative calculation for the genuine projective pole map. -/
theorem projectivePoleEquiv_mk (compact : Bool) (u : Wedge2) (hu : u ≠ 0) :
    projectivePoleEquiv compact (Projectivization.mk ℂ u hu) =
      Projectivization.mk ℂ (pole compact u) ((poleEquiv compact).map_ne_zero_iff.mpr hu) := rfl

/-- Totalized algebraic extension used only to construct the quotient function.
Its geometric domain remains the non-null locus below. -/
theorem exteriorEta_rescaling_total (compact : Bool) (u v : Wedge2)
    (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
    exteriorEta compact (a • u) (b • v) = exteriorEta compact u v := by
  by_cases hu : exteriorHermitian compact u u = 0
  · simp [exteriorEta, exteriorHermitian_smul, hu]
  by_cases hv : exteriorHermitian compact v v = 0
  · simp [exteriorEta, exteriorHermitian_smul, hv]
  exact exteriorEta_rescaling compact u v ⟨hu, hv⟩ a b ha hb

/-- A quotient-level line-pair invariant on the actual exterior projective space.
As usual in Lean, division is totalized; use on the stated non-null locus. -/
def projectiveExteriorEta (compact : Bool) : ExteriorRay → ExteriorRay → ℂ :=
  Quotient.lift₂ (fun u v : {u : Wedge2 // u ≠ 0} => exteriorEta compact u v)
    (by
      rintro u u' v v' ⟨a, ha⟩ ⟨b, hb⟩
      dsimp at ha hb ⊢
      rw [← ha, ← hb]
      exact exteriorEta_rescaling_total compact _ _ (a : ℂ) (b : ℂ) a.ne_zero b.ne_zero)

@[simp] theorem projectiveExteriorEta_mk (compact : Bool)
    (u v : Wedge2) (hu : u ≠ 0) (hv : v ≠ 0) :
    projectiveExteriorEta compact (Projectivization.mk ℂ u hu) (Projectivization.mk ℂ v hv) =
      exteriorEta compact u v := rfl

/-- Non-nullness is itself an intrinsic predicate on actual projective points. -/
def projectiveNonNull (compact : Bool) : ExteriorRay → Prop :=
  Projectivization.lift (fun u : {u : Wedge2 // u ≠ 0} => exteriorHermitian compact u u ≠ 0)
    (by
      intro u v a ha
      have hane : a ≠ 0 := by
        intro hz
        apply u.property
        simpa [hz] using ha
      apply propext
      dsimp
      rw [ha, exteriorHermitian_smul]
      simp [hane])

@[simp] theorem projectiveNonNull_mk (compact : Bool) (u : Wedge2) (hu : u ≠ 0) :
    projectiveNonNull compact (Projectivization.mk ℂ u hu) ↔
      exteriorHermitian compact u u ≠ 0 := Iff.rfl

/-- The chosen volume form does not change the actual projective pole. -/
theorem arbitrary_volume_projective_pole (compact : Bool) (ν : VolumeForm) (hν : ν ≠ 0)
    (u : Wedge2) (hu : u ≠ 0) :
    ∃ hv : volumePole compact ν u ≠ 0,
      Projectivization.mk ℂ (volumePole compact ν u) hv =
        projectivePoleEquiv compact (Projectivization.mk ℂ u hu) := by
  have hp : pole compact u ≠ 0 := (poleEquiv compact).map_ne_zero_iff.mpr hu
  have hc := star_ne_zero.mpr (volumeCoefficient_nonzero ν hν)
  have hv : volumePole compact ν u ≠ 0 := smul_ne_zero hc hp
  refine ⟨hv, ?_⟩
  rw [projectivePoleEquiv_mk, Projectivization.mk_eq_mk_iff']
  exact ⟨star (volumeCoefficient ν), rfl⟩

/-- The homogeneous plane/pole identification also holds as equality of
Mathlib projective subspaces. -/
theorem representedProjectiveLine_eq_polar (compact : Bool) (a b : Homogeneous)
    (hn : QuadranceSpread.gramDet2 compact a b ≠ 0) :
    (Submodule.span ℂ ({a, b} : Set Homogeneous)).projectivization =
      (LinearMap.ker (polarFunctional compact (pole compact (wedge a b)))).projectivization :=
  congrArg (fun P : Submodule ℂ Homogeneous => P.projectivization)
    (representedPlane_eq_polarKernel compact a b hn)

/-- The projective non-null locus has exactly the source's Gram-minor domain. -/
theorem lineRay_nonNull (compact : Bool) (a b : Homogeneous)
    (hab : LinearIndependent ℂ ![a, b]) :
    projectiveNonNull compact (lineRay a b hab) ↔ QuadranceSpread.gramDet2 compact a b ≠ 0 := by
  change exteriorHermitian compact (wedge a b) (wedge a b) ≠ 0 ↔ _
  have h := exteriorDomain_decomposable compact a b a b
  simpa only [ExteriorDomain, QuadranceSpread.LineDomain, and_self] using h

/-- Quotient-level line packets recover the source normalized minor formula. -/
theorem projectiveExteriorEta_lineRay (compact : Bool) (a b c d : Homogeneous)
    (hab : LinearIndependent ℂ ![a, b]) (hcd : LinearIndependent ℂ ![c, d]) :
    projectiveExteriorEta compact (lineRay a b hab) (lineRay c d hcd) =
      QuadranceSpread.linePairEta compact a b c d :=
  exteriorEta_decomposable compact a b c d

end Concise.ExteriorGeometry
