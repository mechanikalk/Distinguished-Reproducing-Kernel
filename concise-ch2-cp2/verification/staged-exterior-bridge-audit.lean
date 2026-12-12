import Concise.QuadranceSpread
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.Tactic.Module

/-!
Staging only.  Actual exterior-square bridge for CDI 4447–4452, using the
first-slot-linear signed Hermitian form and the corrected pole orientation.
The carrier is the actual three-dimensional homogeneous carrier, for both signs.
-/
noncomputable section

namespace Concise.ExteriorBridgeDraft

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

end Concise.ExteriorBridgeDraft

#print axioms Concise.ExteriorBridgeDraft.Wedge2
#print axioms Concise.ExteriorBridgeDraft.wedge
#print axioms Concise.ExteriorBridgeDraft.crossAlternating
#print axioms Concise.ExteriorBridgeDraft.crossLift
#print axioms Concise.ExteriorBridgeDraft.crossLift_wedge
#print axioms Concise.ExteriorBridgeDraft.wedge_add_left
#print axioms Concise.ExteriorBridgeDraft.wedge_smul_left
#print axioms Concise.ExteriorBridgeDraft.wedge_swap
#print axioms Concise.ExteriorBridgeDraft.wedge_add_right
#print axioms Concise.ExteriorBridgeDraft.wedge_smul_right
#print axioms Concise.ExteriorBridgeDraft.wedge_self
#print axioms Concise.ExteriorBridgeDraft.e0
#print axioms Concise.ExteriorBridgeDraft.e1
#print axioms Concise.ExteriorBridgeDraft.e2
#print axioms Concise.ExteriorBridgeDraft.vector_expansion
#print axioms Concise.ExteriorBridgeDraft.wedge_expansion
#print axioms Concise.ExteriorBridgeDraft.fromCross
#print axioms Concise.ExteriorBridgeDraft.fromCross_crossLift
#print axioms Concise.ExteriorBridgeDraft.crossLift_fromCross
#print axioms Concise.ExteriorBridgeDraft.crossEquiv
#print axioms Concise.ExteriorBridgeDraft.exteriorHermitian
#print axioms Concise.ExteriorBridgeDraft.pole
#print axioms Concise.ExteriorBridgeDraft.pole_wedge
#print axioms Concise.ExteriorBridgeDraft.pole_pairing
#print axioms Concise.ExteriorBridgeDraft.exteriorHermitian_decomposable
#print axioms Concise.ExteriorBridgeDraft.exteriorHermitian_smul
#print axioms Concise.ExteriorBridgeDraft.exteriorHermitian_add_left
#print axioms Concise.ExteriorBridgeDraft.exteriorHermitian_swap
#print axioms Concise.ExteriorBridgeDraft.exteriorHermitian_add_right
#print axioms Concise.ExteriorBridgeDraft.exteriorForm
#print axioms Concise.ExteriorBridgeDraft.exteriorForm_unique
#print axioms Concise.ExteriorBridgeDraft.exteriorHermitian_nondegenerate
#print axioms Concise.ExteriorBridgeDraft.exterior_diagonal_star
#print axioms Concise.ExteriorBridgeDraft.pole_add
#print axioms Concise.ExteriorBridgeDraft.pole_smul
#print axioms Concise.ExteriorBridgeDraft.pole_fromCross_pole
#print axioms Concise.ExteriorBridgeDraft.pole_injective
#print axioms Concise.ExteriorBridgeDraft.pole_surjective
#print axioms Concise.ExteriorBridgeDraft.poleEquiv
#print axioms Concise.ExteriorBridgeDraft.ExteriorDomain
#print axioms Concise.ExteriorBridgeDraft.exteriorEta
#print axioms Concise.ExteriorBridgeDraft.exteriorEta_decomposable
#print axioms Concise.ExteriorBridgeDraft.exteriorDomain_decomposable
#print axioms Concise.ExteriorBridgeDraft.exteriorEta_eq_pole_pairEta
#print axioms Concise.ExteriorBridgeDraft.pole_domain
#print axioms Concise.ExteriorBridgeDraft.exteriorEta_rescaling
#print axioms Concise.ExteriorBridgeDraft.exterior_quadrance_eq_polar_spread
#print axioms Concise.ExteriorBridgeDraft.exterior_quadrance_eq_scaled_polar_spread
#print axioms Concise.ExteriorBridgeDraft.pole_decomposable_riesz
#print axioms Concise.ExteriorBridgeDraft.pole_decomposable_incidence
#print axioms Concise.ExteriorBridgeDraft.pole_decomposable_nonzero
#print axioms Concise.ExteriorBridgeDraft.polarFunctional
#print axioms Concise.ExteriorBridgeDraft.representedPlane_eq_polarKernel
