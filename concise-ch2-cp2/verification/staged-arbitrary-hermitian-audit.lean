import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic
import Concise.ExteriorGeometry
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

noncomputable section
namespace ArbitraryHermitianDraft
open Matrix
abbrev Coord := Fin 3 → ℂ
abbrev Gram := Matrix (Fin 3) (Fin 3) ℂ

/-- First-slot-linear form of an arbitrary Gram matrix. -/
def form (G : Gram) (x y : Coord) : ℂ := x ⬝ᵥ G.mulVec (star y)

/-- Exterior coefficient form in the oriented cross-product coordinates. -/
def wedgeForm (G : Gram) (u v : Coord) : ℂ := form G.adjugate.transpose u v

/-- No signature classification is used in this compound-matrix identity. -/
theorem compound_pairing (G : Gram) (a b c d : Coord) :
    wedgeForm G (crossProduct a b) (crossProduct c d) =
      form G a c * form G b d - form G a d * form G b c := by
  simp [wedgeForm, form, Matrix.adjugate_fin_three, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three, cross_apply]
  ring

/-- Adjugate Riesz solution in an arbitrary nondegenerate Gram carrier. -/
def coordinatePole (G : Gram) (u : Coord) : Coord :=
  star (G.det⁻¹ • G.adjugate.mulVec u)

theorem coordinate_riesz (G : Gram) (hG : G.det ≠ 0) (u x : Coord) :
    form G x (coordinatePole G u) = x ⬝ᵥ u := by
  simp only [form, coordinatePole, star_star, mulVec_smul, mulVec_mulVec,
    Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_smul]
  simp [hG]

theorem coordinate_pole_pairing (G : Gram) (hG : G.det ≠ 0) (u v : Coord) :
    form G (coordinatePole G u) (coordinatePole G v) =
      (star G.det)⁻¹ * star (wedgeForm G u v) := by
  rw [coordinate_riesz G hG]
  simp only [coordinatePole, star_smul, star_inv₀, smul_dotProduct, smul_eq_mul]
  congr 1
  simp [wedgeForm, form, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    StarMul.star_mul]
  ring

theorem hermitian_det_real (G : Gram) (hG : G.IsHermitian) : star G.det = G.det := by
  rw [← Matrix.det_conjTranspose, hG.eq]


theorem form_swap (G : Gram) (hG : G.IsHermitian) (x y : Coord) :
    form G y x = star (form G x y) := by
  simp [form, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hG.apply]
  ring

theorem wedgeForm_diagonal_real (G : Gram) (hG : G.IsHermitian) (u : Coord) :
    star (wedgeForm G u u) = wedgeForm G u u :=
  (form_swap G.adjugate.transpose hG.adjugate.transpose u u).symm

/-- Normalization cancels any nonzero real factor, including a negative one. -/
theorem normalized_scaled_star (c z x y : ℂ) (hc : c ≠ 0) (hcr : star c = c)
    (hx : x ≠ 0) (hy : y ≠ 0) (hxr : star x = x) (hyr : star y = y) :
    (Complex.normSq (c * star z) : ℂ) / ((c * star x) * (c * star y)) =
      (Complex.normSq z : ℂ) / (x * y) := by
  have hnorm (w : ℂ) : (Complex.normSq w : ℂ) = star w * w :=
    Complex.normSq_eq_conj_mul_self
  rw [hnorm, hnorm, hxr, hyr]
  simp only [StarMul.star_mul, star_star, hcr]
  field_simp [hc, hx, hy]

def pairEta (G : Gram) (x y : Coord) : ℂ :=
  (Complex.normSq (form G x y) : ℂ) / (form G x x * form G y y)

def wedgeEta (G : Gram) (u v : Coord) : ℂ :=
  (Complex.normSq (wedgeForm G u v) : ℂ) / (wedgeForm G u u * wedgeForm G v v)

theorem coordinate_modulus (G : Gram) (hG : G.IsHermitian) (hdet : G.det ≠ 0)
    (u v : Coord) (hu : wedgeForm G u u ≠ 0) (hv : wedgeForm G v v ≠ 0) :
    pairEta G (coordinatePole G u) (coordinatePole G v) = wedgeEta G u v := by
  unfold pairEta wedgeEta
  rw [coordinate_pole_pairing G hdet, coordinate_pole_pairing G hdet,
    coordinate_pole_pairing G hdet, hermitian_det_real G hG]
  exact normalized_scaled_star _ _ _ _ (inv_ne_zero hdet)
    (by rw [star_inv₀, hermitian_det_real G hG]) hu hv
    (wedgeForm_diagonal_real G hG u) (wedgeForm_diagonal_real G hG v)




/-- Genuine sesquilinear map of an arbitrary Gram matrix. -/
def matrixSesq (G : Gram) : Coord →ₗ[ℂ] Coord →ₗ⋆[ℂ] ℂ where
  toFun x :=
    { toFun := form G x
      map_add' y z := by simp [form, Matrix.mulVec_add, dotProduct_add]
      map_smul' r y := by simp [form, Matrix.mulVec_smul, dotProduct_smul] }
  map_add' x y := by ext z; simp [form, add_dotProduct]
  map_smul' r x := by ext y; simp [form, smul_dotProduct]

def coordinatePoleMap (G : Gram) : Coord →ₗ⋆[ℂ] Coord where
  toFun := coordinatePole G
  map_add' u v := by simp [coordinatePole, Matrix.mulVec_add, smul_add]
  map_smul' r u := by
    simp [coordinatePole, Matrix.mulVec_smul, smul_smul, mul_comm]

theorem coordinate_inverse_pole (G : Gram) (hG : G.det ≠ 0) (u : Coord) :
    G.mulVec (star (coordinatePole G u)) = u := by
  simp [coordinatePole, Matrix.mulVec_smul, Matrix.mul_adjugate, Matrix.smul_mulVec, smul_smul, hG]

theorem coordinate_pole_inverse (G : Gram) (hG : G.det ≠ 0) (x : Coord) :
    coordinatePole G (G.mulVec (star x)) = x := by
  simp [coordinatePole, Matrix.adjugate_mul, Matrix.smul_mulVec, smul_smul, hG]

def coordinatePoleEquiv (G : Gram) (hG : G.det ≠ 0) : Coord ≃ₗ⋆[ℂ] Coord :=
  { coordinatePoleMap G with
    invFun := fun x => G.mulVec (star x)
    left_inv := coordinate_inverse_pole G hG
    right_inv := coordinate_pole_inverse G hG }

section Carrier
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

abbrev HermitianForm (V : Type*) [AddCommGroup V] [Module ℂ V] := V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ

def gram (B : HermitianForm V) (e : Module.Basis (Fin 3) ℂ V) : Gram :=
  LinearMap.toMatrix₂ e e B

theorem gram_coordinates (B : HermitianForm V) (e : Module.Basis (Fin 3) ℂ V) (x y : V) :
    form (gram B e) (e.equivFun x) (e.equivFun y) = B x y := by
  simpa [form, gram] using (apply_eq_dotProduct_toMatrix₂_mulVec e e B x y).symm

theorem gram_hermitian (B : HermitianForm V) (e : Module.Basis (Fin 3) ℂ V)
    (hB : ∀ x y, B y x = star (B x y)) : (gram B e).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [gram, LinearMap.toMatrix₂_apply]
  exact (hB (e j) (e i)).symm

/-- Gram invertibility follows from intrinsic nondegeneracy; it is not an
additional classification or determinant assumption on the arbitrary carrier. -/
theorem gram_det_nonzero (B : HermitianForm V) (e : Module.Basis (Fin 3) ℂ V)
    (hB : B.Nondegenerate) : (gram B e).det ≠ 0 := by
  intro hz
  obtain ⟨v, hv, hzero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  have heq : e.equivFun.symm (star v) = 0 := by
    apply hB.2
    intro x
    rw [← gram_coordinates B e]
    simp only [LinearEquiv.apply_symm_apply, form, star_star, hzero, dotProduct_zero]
  apply hv
  have h := congrArg e.equivFun heq
  simp only [LinearEquiv.apply_symm_apply, map_zero] at h
  simpa only [star_star, star_zero] using congrArg star h

abbrev Wedge (V : Type*) [AddCommGroup V] [Module ℂ V] := ⋀[ℂ]^2 V

def wedge (a b : V) : Wedge V := exteriorPower.ιMulti ℂ 2 ![a, b]

def exteriorCoordinates (e : Module.Basis (Fin 3) ℂ V) : Wedge V →ₗ[ℂ] Coord :=
  Concise.ExteriorGeometry.crossLift.comp (exteriorPower.map 2 e.equivFun.toLinearMap)

theorem exteriorCoordinates_wedge (e : Module.Basis (Fin 3) ℂ V) (a b : V) :
    exteriorCoordinates e (wedge a b) = crossProduct (e.equivFun a) (e.equivFun b) := by
  simp only [exteriorCoordinates, LinearMap.comp_apply, wedge, exteriorPower.map_apply_ιMulti]
  have hf : e.equivFun.toLinearMap ∘ ![a, b] = ![e.equivFun a, e.equivFun b] := by
    ext i
    fin_cases i <;> rfl
  rw [hf]
  exact Concise.ExteriorGeometry.crossLift_wedge _ _

def exteriorCoordinateEquiv (e : Module.Basis (Fin 3) ℂ V) : Wedge V ≃ₗ[ℂ] Coord :=
  LinearEquiv.ofBijective (exteriorCoordinates e)
    ⟨Concise.ExteriorGeometry.crossEquiv.injective.comp
      (exteriorPower.map_injective_field (n := 2) e.equivFun.injective),
     Concise.ExteriorGeometry.crossEquiv.surjective.comp
      (exteriorPower.map_surjective (n := 2) e.equivFun.surjective)⟩

/-- A form on the actual exterior square of an arbitrary carrier. -/
def inducedForm (B : HermitianForm V) (e : Module.Basis (Fin 3) ℂ V)
    (u v : Wedge V) : ℂ := wedgeForm (gram B e) (exteriorCoordinates e u) (exteriorCoordinates e v)

theorem inducedForm_decomposable (B : HermitianForm V) (e : Module.Basis (Fin 3) ℂ V)
    (a b c d : V) :
    inducedForm B e (wedge a b) (wedge c d) = B a c * B b d - B a d * B b c := by
  rw [inducedForm, exteriorCoordinates_wedge, exteriorCoordinates_wedge, compound_pairing]
  simp only [gram_coordinates]


/-- Bundled induced form on the actual exterior square of V. -/
def inducedSesq (B : HermitianForm V) (e : Module.Basis (Fin 3) ℂ V) :
    Wedge V →ₗ[ℂ] Wedge V →ₗ⋆[ℂ] ℂ :=
  ((matrixSesq (gram B e).adjugate.transpose).comp (exteriorCoordinates e)).compl₂
    (exteriorCoordinates e)

theorem inducedForm_hermitian (B : HermitianForm V) (e : Module.Basis (Fin 3) ℂ V)
    (hB : ∀ x y, B y x = star (B x y)) (u v : Wedge V) :
    inducedForm B e v u = star (inducedForm B e u v) :=
  form_swap _ (gram_hermitian B e hB).adjugate.transpose _ _

/-- The induced form is independent of the auxiliary basis. -/
theorem inducedForm_basis_independent (B : HermitianForm V)
    (e f : Module.Basis (Fin 3) ℂ V) (u v : Wedge V) :
    inducedForm B e u v = inducedForm B f u v := by
  have heq : inducedSesq B e = inducedSesq B f := by
    apply LinearMap.ext_on_range (exteriorPower.ιMulti_span ℂ 2 V)
    intro a
    apply LinearMap.ext_on_range (exteriorPower.ιMulti_span ℂ 2 V)
    intro b
    have ha : a = ![a 0, a 1] := by ext i; fin_cases i <;> rfl
    have hb : b = ![b 0, b 1] := by ext i; fin_cases i <;> rfl
    rw [ha, hb]
    change inducedForm B e (wedge (a 0) (a 1)) (wedge (b 0) (b 1)) =
      inducedForm B f (wedge (a 0) (a 1)) (wedge (b 0) (b 1))
    rw [inducedForm_decomposable, inducedForm_decomposable]
  exact congrArg (fun H : Wedge V →ₗ[ℂ] Wedge V →ₗ⋆[ℂ] ℂ => H u v) heq

/-- Arbitrary nondegenerate form gives an actual conjugate-linear pole equivalence. -/
def poleEquiv (B : HermitianForm V) (e : Module.Basis (Fin 3) ℂ V) (hB : B.Nondegenerate) :
    Wedge V ≃ₗ⋆[ℂ] V :=
  ((exteriorCoordinateEquiv e).trans
    (coordinatePoleEquiv (gram B e) (gram_det_nonzero B e hB))).trans e.equivFun.symm

theorem coordinates_pole (B : HermitianForm V) (e : Module.Basis (Fin 3) ℂ V)
    (hB : B.Nondegenerate) (u : Wedge V) :
    e.equivFun (poleEquiv B e hB u) = coordinatePole (gram B e) (exteriorCoordinates e u) := by
  change e.equivFun (e.equivFun.symm _) = _
  exact e.equivFun.apply_symm_apply _

theorem pole_pairing (B : HermitianForm V) (e : Module.Basis (Fin 3) ℂ V)
    (hB : B.Nondegenerate) (u v : Wedge V) :
    B (poleEquiv B e hB u) (poleEquiv B e hB v) =
      (star (gram B e).det)⁻¹ * star (inducedForm B e u v) := by
  rw [← gram_coordinates B e, coordinates_pole, coordinates_pole]
  exact coordinate_pole_pairing _ (gram_det_nonzero B e hB) _ _

def pairModulus (B : HermitianForm V) (x y : V) : ℂ :=
  (Complex.normSq (B x y) : ℂ) / (B x x * B y y)

def exteriorModulus (B : HermitianForm V) (e : Module.Basis (Fin 3) ℂ V)
    (u v : Wedge V) : ℂ :=
  (Complex.normSq (inducedForm B e u v) : ℂ) /
    (inducedForm B e u u * inducedForm B e v v)

theorem standard_modulus (B : HermitianForm V) (e : Module.Basis (Fin 3) ℂ V)
    (hB : B.Nondegenerate) (hHerm : ∀ x y, B y x = star (B x y))
    (u v : Wedge V) (hu : inducedForm B e u u ≠ 0) (hv : inducedForm B e v v ≠ 0) :
    pairModulus B (poleEquiv B e hB u) (poleEquiv B e hB v) = exteriorModulus B e u v := by
  have hc := coordinate_modulus (gram B e) (gram_hermitian B e hHerm)
    (gram_det_nonzero B e hB) (exteriorCoordinates e u) (exteriorCoordinates e v) hu hv
  simpa only [pairEta, wedgeEta, ← coordinates_pole B e hB, gram_coordinates,
    pairModulus, exteriorModulus, inducedForm] using hc


/-- Every complex dimension-three carrier supplies the auxiliary basis used
above. This is an ordinary vector-space basis, not a Hermitian classification. -/
def basisThree [FiniteDimensional ℂ V] (hdim : Module.finrank ℂ V = 3) :
    Module.Basis (Fin 3) ℂ V := Module.finBasisOfFinrankEq ℂ V hdim

theorem basisVolume_coordinates (e : Module.Basis (Fin 3) ℂ V) (v : Fin 3 → V) :
    e.det v = Matrix.det (fun i => e.equivFun (v i)) := by
  rw [Module.Basis.det_apply, ← Matrix.det_transpose (e.toMatrix v)]
  congr 1

theorem basisVolume_cross (e : Module.Basis (Fin 3) ℂ V) (a b x : V) :
    (e.equivFun x) ⬝ᵥ crossProduct (e.equivFun a) (e.equivFun b) = e.det ![a, b, x] := by
  rw [basisVolume_coordinates]
  simp [Matrix.det_fin_three, cross_apply, dotProduct, Fin.sum_univ_three]
  ring

theorem standard_riesz (B : HermitianForm V) (e : Module.Basis (Fin 3) ℂ V)
    (hB : B.Nondegenerate) (a b x : V) :
    B x (poleEquiv B e hB (wedge a b)) = e.det ![a, b, x] := by
  rw [← gram_coordinates B e, coordinates_pole, coordinate_riesz _ (gram_det_nonzero B e hB),
    exteriorCoordinates_wedge]
  exact basisVolume_cross e a b x

abbrev Volume (V : Type*) [AddCommGroup V] [Module ℂ V] := V [⋀^Fin 3]→ₗ[ℂ] ℂ

def volumePoleEquiv (B : HermitianForm V) (e : Module.Basis (Fin 3) ℂ V)
    (hB : B.Nondegenerate) (ν : Volume V) (hν : ν ≠ 0) : Wedge V ≃ₗ⋆[ℂ] V :=
  (poleEquiv B e hB).trans (LinearEquiv.smulOfNeZero ℂ V (star (ν e))
    (star_ne_zero.mpr ((ν.map_basis_ne_zero_iff e).mpr hν)))

theorem volumePole_apply (B : HermitianForm V) (e : Module.Basis (Fin 3) ℂ V)
    (hB : B.Nondegenerate) (ν : Volume V) (hν : ν ≠ 0) (u : Wedge V) :
    volumePoleEquiv B e hB ν hν u = star (ν e) • poleEquiv B e hB u := rfl

theorem arbitrary_volume_riesz (B : HermitianForm V) (e : Module.Basis (Fin 3) ℂ V)
    (hB : B.Nondegenerate) (ν : Volume V) (hν : ν ≠ 0) (a b x : V) :
    B x (volumePoleEquiv B e hB ν hν (wedge a b)) = ν ![a, b, x] := by
  rw [volumePole_apply, LinearMap.map_smulₛₗ]
  simp only [starRingEnd_apply, star_star, smul_eq_mul, standard_riesz]
  conv_rhs => rw [ν.eq_smul_basis_det e]
  simp only [AlternatingMap.smul_apply, smul_eq_mul]

theorem right_unique (B : HermitianForm V) (hB : B.Nondegenerate) (p q : V)
    (h : ∀ x, B x p = B x q) : p = q := by
  apply sub_eq_zero.mp
  apply hB.2
  intro x
  rw [map_sub, h x, sub_self]

theorem arbitrary_volume_riesz_unique (B : HermitianForm V) (e : Module.Basis (Fin 3) ℂ V)
    (hB : B.Nondegenerate) (ν : Volume V) (hν : ν ≠ 0) (a b : V) :
    ∃! p : V, ∀ x, B x p = ν ![a, b, x] := by
  refine ⟨volumePoleEquiv B e hB ν hν (wedge a b),
    arbitrary_volume_riesz B e hB ν hν a b, ?_⟩
  intro p hp
  apply right_unique B hB
  intro x
  exact (hp x).trans (arbitrary_volume_riesz B e hB ν hν a b x).symm

/-- The volume pole itself is independent of the auxiliary coordinates. -/
theorem volumePole_basis_independent (B : HermitianForm V)
    (e f : Module.Basis (Fin 3) ℂ V) (hB : B.Nondegenerate)
    (ν : Volume V) (hν : ν ≠ 0) (u : Wedge V) :
    volumePoleEquiv B e hB ν hν u = volumePoleEquiv B f hB ν hν u := by
  have heq : (volumePoleEquiv B e hB ν hν).toLinearMap =
      (volumePoleEquiv B f hB ν hν).toLinearMap := by
    apply LinearMap.ext_on_range (exteriorPower.ιMulti_span ℂ 2 V)
    intro a
    have ha : a = ![a 0, a 1] := by ext i; fin_cases i <;> rfl
    rw [ha]
    change volumePoleEquiv B e hB ν hν (wedge (a 0) (a 1)) =
      volumePoleEquiv B f hB ν hν (wedge (a 0) (a 1))
    apply right_unique B hB
    intro x
    rw [arbitrary_volume_riesz, arbitrary_volume_riesz]
  exact congrArg (fun P : Wedge V →ₗ⋆[ℂ] V => P u) heq

def volumeFactor (B : HermitianForm V) (e : Module.Basis (Fin 3) ℂ V) (ν : Volume V) : ℂ :=
  (Complex.normSq (ν e) : ℂ) * (gram B e).det⁻¹

theorem volumeFactor_real (B : HermitianForm V) (e : Module.Basis (Fin 3) ℂ V)
    (hHerm : ∀ x y, B y x = star (B x y)) (ν : Volume V) :
    star (volumeFactor B e ν) = volumeFactor B e ν := by
  simp [volumeFactor, hermitian_det_real _ (gram_hermitian B e hHerm), mul_comm]

theorem volumeFactor_nonzero (B : HermitianForm V) (e : Module.Basis (Fin 3) ℂ V)
    (hB : B.Nondegenerate) (ν : Volume V) (hν : ν ≠ 0) : volumeFactor B e ν ≠ 0 := by
  apply mul_ne_zero _ (inv_ne_zero (gram_det_nonzero B e hB))
  have hn : Complex.normSq (ν e) ≠ 0 := mt Complex.normSq_eq_zero.mp
    ((ν.map_basis_ne_zero_iff e).mpr hν)
  exact_mod_cast hn

/-- The general determinant/volume factor is real and nonzero, but can have
either sign. Nothing here assumes the desired normalized identity. -/
theorem volume_pole_pairing (B : HermitianForm V) (e : Module.Basis (Fin 3) ℂ V)
    (hB : B.Nondegenerate) (hHerm : ∀ x y, B y x = star (B x y))
    (ν : Volume V) (hν : ν ≠ 0) (u v : Wedge V) :
    B (volumePoleEquiv B e hB ν hν u) (volumePoleEquiv B e hB ν hν v) =
      volumeFactor B e ν * star (inducedForm B e u v) := by
  rw [volumePole_apply, volumePole_apply]
  simp only [map_smul, LinearMap.smul_apply, LinearMap.map_smulₛₗ,
    starRingEnd_apply, star_star, smul_eq_mul]
  rw [pole_pairing, hermitian_det_real _ (gram_hermitian B e hHerm)]
  have hn : (Complex.normSq (ν e) : ℂ) = star (ν e) * ν e :=
    Complex.normSq_eq_conj_mul_self
  rw [volumeFactor, hn]
  ring

theorem arbitrary_volume_modulus (B : HermitianForm V) (e : Module.Basis (Fin 3) ℂ V)
    (hB : B.Nondegenerate) (hHerm : ∀ x y, B y x = star (B x y))
    (ν : Volume V) (hν : ν ≠ 0) (u v : Wedge V)
    (hu : inducedForm B e u u ≠ 0) (hv : inducedForm B e v v ≠ 0) :
    pairModulus B (volumePoleEquiv B e hB ν hν u) (volumePoleEquiv B e hB ν hν v) =
      exteriorModulus B e u v := by
  unfold pairModulus exteriorModulus
  rw [volume_pole_pairing B e hB hHerm, volume_pole_pairing B e hB hHerm,
    volume_pole_pairing B e hB hHerm]
  exact normalized_scaled_star _ _ _ _ (volumeFactor_nonzero B e hB ν hν)
    (volumeFactor_real B e hHerm ν) hu hv
    (inducedForm_hermitian B e hHerm u u).symm
    (inducedForm_hermitian B e hHerm v v).symm

theorem volume_poles_nonnull (B : HermitianForm V) (e : Module.Basis (Fin 3) ℂ V)
    (hB : B.Nondegenerate) (hHerm : ∀ x y, B y x = star (B x y))
    (ν : Volume V) (hν : ν ≠ 0) (u : Wedge V) (hu : inducedForm B e u u ≠ 0) :
    B (volumePoleEquiv B e hB ν hν u) (volumePoleEquiv B e hB ν hν u) ≠ 0 := by
  rw [volume_pole_pairing B e hB hHerm]
  exact mul_ne_zero (volumeFactor_nonzero B e hB ν hν) (star_ne_zero.mpr hu)


/-- Orthogonal projection residual for an arbitrary first-slot-linear form. -/
def projected (B : HermitianForm V) (x p : V) : V := x - (B x p / B p p) • p

theorem projected_norm (B : HermitianForm V) (hHerm : ∀ x y, B y x = star (B x y))
    (x p : V) (hp : B p p ≠ 0) :
    B (projected B x p) (projected B x p) = B x x - (Complex.normSq (B x p) : ℂ) / B p p := by
  have hpp : star (B p p) = B p p := (hHerm p p).symm
  have hn : (Complex.normSq (B x p) : ℂ) = star (B x p) * B x p :=
    Complex.normSq_eq_conj_mul_self
  simp only [projected, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
    LinearMap.map_smulₛₗ, starRingEnd_apply, smul_eq_mul, star_div₀, hpp, hHerm x p, hn]
  field_simp [hp]
  ring

def projectionQuadrance (B : HermitianForm V) (x p : V) : ℂ :=
  B (projected B x p) (projected B x p) / B x x

theorem projection_quadrance_eq (B : HermitianForm V)
    (hHerm : ∀ x y, B y x = star (B x y)) (x p : V)
    (hx : B x x ≠ 0) (hp : B p p ≠ 0) :
    projectionQuadrance B x p = 1 - pairModulus B x p := by
  rw [projectionQuadrance, projected_norm B hHerm x p hp, pairModulus]
  field_simp [hx, hp]

/-- The polar spread is an actual projection readout, derived to equal the
complement of the induced exterior modulus. -/
theorem arbitrary_volume_polar_spread (B : HermitianForm V) (e : Module.Basis (Fin 3) ℂ V)
    (hB : B.Nondegenerate) (hHerm : ∀ x y, B y x = star (B x y))
    (ν : Volume V) (hν : ν ≠ 0) (u v : Wedge V)
    (hu : inducedForm B e u u ≠ 0) (hv : inducedForm B e v v ≠ 0) :
    projectionQuadrance B (volumePoleEquiv B e hB ν hν u)
      (volumePoleEquiv B e hB ν hν v) = 1 - exteriorModulus B e u v := by
  rw [projection_quadrance_eq B hHerm _ _
    (volume_poles_nonnull B e hB hHerm ν hν u hu)
    (volume_poles_nonnull B e hB hHerm ν hν v hv)]
  rw [arbitrary_volume_modulus B e hB hHerm ν hν u v hu hv]

def polarKernel (B : HermitianForm V) (p : V) : Submodule ℂ V :=
  LinearMap.ker (B.flip p)

/-- Equality of actual homogeneous subspaces, for a general nondegenerate
Hermitian carrier and every nonzero volume form. -/
theorem represented_plane_eq_polar (B : HermitianForm V) (e : Module.Basis (Fin 3) ℂ V)
    (hB : B.Nondegenerate) (hHerm : ∀ x y, B y x = star (B x y))
    (ν : Volume V) (hν : ν ≠ 0) (a b : V)
    (hab : inducedForm B e (wedge a b) (wedge a b) ≠ 0) :
    Submodule.span ℂ ({a, b} : Set V) =
      polarKernel B (volumePoleEquiv B e hB ν hν (wedge a b)) := by
  let p := volumePoleEquiv B e hB ν hν (wedge a b)
  have hp : B p p ≠ 0 := volume_poles_nonnull B e hB hHerm ν hν _ hab
  have hνabp : ν ![a, b, p] ≠ 0 := by
    rw [← arbitrary_volume_riesz B e hB ν hν a b p]
    exact hp
  have hd : e.det ![a, b, p] ≠ 0 := by
    intro hz
    apply hνabp
    rw [ν.eq_smul_basis_det e]
    simp only [AlternatingMap.smul_apply, hz, smul_zero]
  have hbas := (e.is_basis_iff_det).mpr (isUnit_iff_ne_zero.mpr hd)
  let F : Module.Basis (Fin 3) ℂ V := Module.Basis.mk hbas.1 hbas.2.ge
  have hF (i : Fin 3) : F i = (![a, b, p] : Fin 3 → V) i := by simp [F]
  have ha : B a p = 0 := by
    rw [arbitrary_volume_riesz]
    exact ν.map_eq_zero_of_eq ![a, b, a] (i := 0) (j := 2) rfl (by decide)
  have hb : B b p = 0 := by
    rw [arbitrary_volume_riesz]
    exact ν.map_eq_zero_of_eq ![a, b, b] (i := 1) (j := 2) rfl (by decide)
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hb
  · intro x hx
    change B x p = 0 at hx
    have hdecomp : F.repr x 0 • a + F.repr x 1 • b + F.repr x 2 • p = x := by
      simpa only [Fin.sum_univ_three, hF, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two] using F.sum_repr x
    have heq := congrArg (fun y => B y p) hdecomp
    have hz : F.repr x 2 * B p p = 0 := by
      simpa only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul, ha, hb, hx, mul_zero, zero_add] using heq
    have hc : F.repr x 2 = 0 := (mul_eq_zero.mp hz).resolve_right hp
    rw [hc, zero_smul, add_zero] at hdecomp
    rw [← hdecomp]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

theorem represented_projective_line_eq_polar (B : HermitianForm V)
    (e : Module.Basis (Fin 3) ℂ V) (hB : B.Nondegenerate)
    (hHerm : ∀ x y, B y x = star (B x y)) (ν : Volume V) (hν : ν ≠ 0) (a b : V)
    (hab : inducedForm B e (wedge a b) (wedge a b) ≠ 0) :
    (Submodule.span ℂ ({a, b} : Set V)).projectivization =
      (polarKernel B (volumePoleEquiv B e hB ν hν (wedge a b))).projectivization :=
  congrArg (fun P : Submodule ℂ V => P.projectivization)
    (represented_plane_eq_polar B e hB hHerm ν hν a b hab)

/-- Full arbitrary-carrier scope: the only structural hypotheses are complex
module structure, dimension three, a nondegenerate Hermitian form, and a nonzero
actual volume form. The auxiliary basis is constructed from dimension, and both
line non-null domains remain explicit. -/
theorem arbitrary_three_dimensional_exterior_polar [FiniteDimensional ℂ V]
    (hdim : Module.finrank ℂ V = 3) (B : HermitianForm V) (hB : B.Nondegenerate)
    (hHerm : ∀ x y, B y x = star (B x y)) (ν : Volume V) (hν : ν ≠ 0)
    (u v : Wedge V)
    (hu : inducedForm B (basisThree hdim) u u ≠ 0)
    (hv : inducedForm B (basisThree hdim) v v ≠ 0) :
    pairModulus B (volumePoleEquiv B (basisThree hdim) hB ν hν u)
      (volumePoleEquiv B (basisThree hdim) hB ν hν v) =
        exteriorModulus B (basisThree hdim) u v ∧
    projectionQuadrance B (volumePoleEquiv B (basisThree hdim) hB ν hν u)
      (volumePoleEquiv B (basisThree hdim) hB ν hν v) =
        1 - exteriorModulus B (basisThree hdim) u v :=
  ⟨arbitrary_volume_modulus B _ hB hHerm ν hν u v hu hv,
    arbitrary_volume_polar_spread B _ hB hHerm ν hν u v hu hv⟩


/-- The induced exterior form is intrinsically nondegenerate, not merely
non-null on the two lines used in the normalized formula. -/
theorem inducedSesq_nondegenerate (B : HermitianForm V)
    (e : Module.Basis (Fin 3) ℂ V) (hB : B.Nondegenerate) :
    (inducedSesq B e).Nondegenerate := by
  constructor
  · intro u hu
    apply (poleEquiv B e hB).injective
    rw [map_zero]
    apply hB.1
    intro y
    obtain ⟨v, rfl⟩ := (poleEquiv B e hB).surjective y
    rw [pole_pairing]
    have hz : inducedForm B e u v = 0 := hu v
    rw [hz, star_zero, mul_zero]
  · intro v hv
    apply (poleEquiv B e hB).injective
    rw [map_zero]
    apply hB.2
    intro y
    obtain ⟨u, rfl⟩ := (poleEquiv B e hB).surjective y
    rw [pole_pairing]
    have hz : inducedForm B e u v = 0 := hv u
    rw [hz, star_zero, mul_zero]

/-- Genuine projectivization of the arbitrary-volume conjugate-linear Riesz
identification; its inverse is induced by the proved semilinear inverse. -/
def projectivePoleEquiv (B : HermitianForm V) (e : Module.Basis (Fin 3) ℂ V)
    (hB : B.Nondegenerate) (ν : Volume V) (hν : ν ≠ 0) :
    Projectivization ℂ (Wedge V) ≃ Projectivization ℂ V where
  toFun := Projectivization.map (volumePoleEquiv B e hB ν hν).toLinearMap
    (volumePoleEquiv B e hB ν hν).injective
  invFun := Projectivization.map (volumePoleEquiv B e hB ν hν).symm.toLinearMap
    (volumePoleEquiv B e hB ν hν).symm.injective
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

@[simp] theorem projectivePoleEquiv_mk (B : HermitianForm V)
    (e : Module.Basis (Fin 3) ℂ V) (hB : B.Nondegenerate)
    (ν : Volume V) (hν : ν ≠ 0) (u : Wedge V) (hu : u ≠ 0) :
    projectivePoleEquiv B e hB ν hν (Projectivization.mk ℂ u hu) =
      Projectivization.mk ℂ (volumePoleEquiv B e hB ν hν u)
        ((volumePoleEquiv B e hB ν hν).map_ne_zero_iff.mpr hu) := rfl

/-- Every nonzero actual volume form induces the same projective pole map. -/
theorem projectivePole_volume_independent (B : HermitianForm V)
    (e : Module.Basis (Fin 3) ℂ V) (hB : B.Nondegenerate)
    (ν μ : Volume V) (hν : ν ≠ 0) (hμ : μ ≠ 0)
    (q : Projectivization ℂ (Wedge V)) :
    projectivePoleEquiv B e hB ν hν q = projectivePoleEquiv B e hB μ hμ q := by
  induction q using Projectivization.ind with
  | h u hu =>
    rw [projectivePoleEquiv_mk, projectivePoleEquiv_mk]
    have hp := (poleEquiv B e hB).map_ne_zero_iff.mpr hu
    have hνp : Projectivization.mk ℂ (volumePoleEquiv B e hB ν hν u)
        ((volumePoleEquiv B e hB ν hν).map_ne_zero_iff.mpr hu) =
        Projectivization.mk ℂ (poleEquiv B e hB u) hp := by
      rw [Projectivization.mk_eq_mk_iff']
      exact ⟨star (ν e), volumePole_apply B e hB ν hν u⟩
    have hμp : Projectivization.mk ℂ (volumePoleEquiv B e hB μ hμ u)
        ((volumePoleEquiv B e hB μ hμ).map_ne_zero_iff.mpr hu) =
        Projectivization.mk ℂ (poleEquiv B e hB u) hp := by
      rw [Projectivization.mk_eq_mk_iff']
      exact ⟨star (μ e), volumePole_apply B e hB μ hμ u⟩
    exact hνp.trans hμp.symm

end Carrier
end ArbitraryHermitianDraft

set_option pp.universes true
#check @ArbitraryHermitianDraft.gram_det_nonzero
#check @ArbitraryHermitianDraft.inducedForm_decomposable
#check @ArbitraryHermitianDraft.inducedForm_basis_independent
#check @ArbitraryHermitianDraft.inducedSesq_nondegenerate
#check @ArbitraryHermitianDraft.arbitrary_volume_riesz_unique
#check @ArbitraryHermitianDraft.volumePole_basis_independent
#check @ArbitraryHermitianDraft.volume_pole_pairing
#check @ArbitraryHermitianDraft.arbitrary_volume_modulus
#check @ArbitraryHermitianDraft.arbitrary_volume_polar_spread
#check @ArbitraryHermitianDraft.represented_plane_eq_polar
#check @ArbitraryHermitianDraft.represented_projective_line_eq_polar
#check @ArbitraryHermitianDraft.arbitrary_three_dimensional_exterior_polar
#check @ArbitraryHermitianDraft.projectivePole_volume_independent
#print axioms ArbitraryHermitianDraft.Coord
#print axioms ArbitraryHermitianDraft.Gram
#print axioms ArbitraryHermitianDraft.form
#print axioms ArbitraryHermitianDraft.wedgeForm
#print axioms ArbitraryHermitianDraft.compound_pairing
#print axioms ArbitraryHermitianDraft.coordinatePole
#print axioms ArbitraryHermitianDraft.coordinate_riesz
#print axioms ArbitraryHermitianDraft.coordinate_pole_pairing
#print axioms ArbitraryHermitianDraft.hermitian_det_real
#print axioms ArbitraryHermitianDraft.form_swap
#print axioms ArbitraryHermitianDraft.wedgeForm_diagonal_real
#print axioms ArbitraryHermitianDraft.normalized_scaled_star
#print axioms ArbitraryHermitianDraft.pairEta
#print axioms ArbitraryHermitianDraft.wedgeEta
#print axioms ArbitraryHermitianDraft.coordinate_modulus
#print axioms ArbitraryHermitianDraft.matrixSesq
#print axioms ArbitraryHermitianDraft.coordinatePoleMap
#print axioms ArbitraryHermitianDraft.coordinate_inverse_pole
#print axioms ArbitraryHermitianDraft.coordinate_pole_inverse
#print axioms ArbitraryHermitianDraft.coordinatePoleEquiv
#print axioms ArbitraryHermitianDraft.HermitianForm
#print axioms ArbitraryHermitianDraft.gram
#print axioms ArbitraryHermitianDraft.gram_coordinates
#print axioms ArbitraryHermitianDraft.gram_hermitian
#print axioms ArbitraryHermitianDraft.gram_det_nonzero
#print axioms ArbitraryHermitianDraft.Wedge
#print axioms ArbitraryHermitianDraft.wedge
#print axioms ArbitraryHermitianDraft.exteriorCoordinates
#print axioms ArbitraryHermitianDraft.exteriorCoordinates_wedge
#print axioms ArbitraryHermitianDraft.exteriorCoordinateEquiv
#print axioms ArbitraryHermitianDraft.inducedForm
#print axioms ArbitraryHermitianDraft.inducedForm_decomposable
#print axioms ArbitraryHermitianDraft.inducedSesq
#print axioms ArbitraryHermitianDraft.inducedForm_hermitian
#print axioms ArbitraryHermitianDraft.inducedForm_basis_independent
#print axioms ArbitraryHermitianDraft.poleEquiv
#print axioms ArbitraryHermitianDraft.coordinates_pole
#print axioms ArbitraryHermitianDraft.pole_pairing
#print axioms ArbitraryHermitianDraft.pairModulus
#print axioms ArbitraryHermitianDraft.exteriorModulus
#print axioms ArbitraryHermitianDraft.standard_modulus
#print axioms ArbitraryHermitianDraft.basisThree
#print axioms ArbitraryHermitianDraft.basisVolume_coordinates
#print axioms ArbitraryHermitianDraft.basisVolume_cross
#print axioms ArbitraryHermitianDraft.standard_riesz
#print axioms ArbitraryHermitianDraft.Volume
#print axioms ArbitraryHermitianDraft.volumePoleEquiv
#print axioms ArbitraryHermitianDraft.volumePole_apply
#print axioms ArbitraryHermitianDraft.arbitrary_volume_riesz
#print axioms ArbitraryHermitianDraft.right_unique
#print axioms ArbitraryHermitianDraft.arbitrary_volume_riesz_unique
#print axioms ArbitraryHermitianDraft.volumePole_basis_independent
#print axioms ArbitraryHermitianDraft.volumeFactor
#print axioms ArbitraryHermitianDraft.volumeFactor_real
#print axioms ArbitraryHermitianDraft.volumeFactor_nonzero
#print axioms ArbitraryHermitianDraft.volume_pole_pairing
#print axioms ArbitraryHermitianDraft.arbitrary_volume_modulus
#print axioms ArbitraryHermitianDraft.volume_poles_nonnull
#print axioms ArbitraryHermitianDraft.projected
#print axioms ArbitraryHermitianDraft.projected_norm
#print axioms ArbitraryHermitianDraft.projectionQuadrance
#print axioms ArbitraryHermitianDraft.projection_quadrance_eq
#print axioms ArbitraryHermitianDraft.arbitrary_volume_polar_spread
#print axioms ArbitraryHermitianDraft.polarKernel
#print axioms ArbitraryHermitianDraft.represented_plane_eq_polar
#print axioms ArbitraryHermitianDraft.represented_projective_line_eq_polar
#print axioms ArbitraryHermitianDraft.arbitrary_three_dimensional_exterior_polar
#print axioms ArbitraryHermitianDraft.inducedSesq_nondegenerate
#print axioms ArbitraryHermitianDraft.projectivePoleEquiv
#print axioms ArbitraryHermitianDraft.projectivePoleEquiv_mk
#print axioms ArbitraryHermitianDraft.projectivePole_volume_independent
