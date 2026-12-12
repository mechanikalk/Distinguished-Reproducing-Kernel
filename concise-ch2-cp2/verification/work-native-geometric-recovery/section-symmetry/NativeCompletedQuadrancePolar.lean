import NativeCompletedQuadranceDomain

/-! Corrected signed cross-poles and polar spread. The volume form is
linear in the variable, so the variable belongs in the first Hermitian slot.
Independent changes of spanning bases act by conjugate determinants. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 2000000
namespace Concise.NativeCompletedQuadrance
open NativeCompletedScalarAlgebra
open NativeCompletedPointGeometry (Point determinant)

def alternatingProduct (a b : Homogeneous) : Homogeneous :=
  (a.2.1*b.2.2-a.2.2*b.2.1, a.2.2*b.1-a.1*b.2.2, a.1*b.2.1-a.2.1*b.1)

def volume (a b x : Homogeneous) : Scalar :=
  x.1*(a.2.1*b.2.2-a.2.2*b.2.1) - x.2.1*(a.1*b.2.2-a.2.2*b.1) +
    x.2.2*(a.1*b.2.1-a.2.1*b.1)

def crossPole (face : Bool) (a b : Homogeneous) : Homogeneous :=
  let c := alternatingProduct a b
  let s : Scalar := if face then 1 else -1
  (star c.1,s * star c.2.1,s * star c.2.2)

theorem corrected_riesz (face : Bool) (a b x : Homogeneous) :
    signedHermitian face x (crossPole face a b) = volume a b x := by
  cases face <;>
    simp only [crossPole,alternatingProduct,signedHermitian,volume,Bool.false_eq_true,if_false,
      if_true,star_mul,star_involutive,star_one,star_neg,star_sub] <;> grind only

theorem right_nondegenerate (face : Bool) {p q : Homogeneous}
    (h : ∀ x, signedHermitian face x p = signedHermitian face x q) : p=q := by
  have h₀ := h (1,0,0)
  have h₁ := h (0,1,0)
  have h₂ := h (0,0,1)
  have he : (star p.1,star p.2.1,star p.2.2) = (star q.1,star q.2.1,star q.2.2) := by
    cases face <;>
      simp only [signedHermitian,Bool.false_eq_true,if_false,if_true] at h₀ h₁ h₂ <;>
      apply Prod.ext
    all_goals first | (simp only; grind only) | (apply Prod.ext <;> simp only <;> grind only)
  have hs := congrArg (fun x : Homogeneous => (star x.1,star x.2.1,star x.2.2)) he
  simp only [star_involutive] at hs
  exact hs

theorem corrected_riesz_exists_unique (face : Bool) (a b : Homogeneous) :
    ∃ p, (∀ x, signedHermitian face x p = volume a b x) ∧
      ∀ q, (∀ x, signedHermitian face x q = volume a b x) → q=p :=
  ⟨crossPole face a b,corrected_riesz face a b,
    fun _ h => right_nondegenerate face fun x => (h x).trans (corrected_riesz face a b x).symm⟩

theorem pole_incidence (face : Bool) (a b : Homogeneous) :
    signedHermitian face a (crossPole face a b) = 0 ∧
      signedHermitian face b (crossPole face a b) = 0 := by
  rw [corrected_riesz,corrected_riesz]
  unfold volume
  constructor <;> grind only

def exteriorPairing (face : Bool) (a b c d : Homogeneous) : Scalar :=
  signedHermitian face a c * signedHermitian face b d -
    signedHermitian face a d * signedHermitian face b c

theorem mixed_lagrange (face : Bool) (a b c d : Homogeneous) :
    signedHermitian face (crossPole face a b) (crossPole face c d) =
      star (exteriorPairing face a b c d) := by
  rw [corrected_riesz]
  cases face <;>
    simp only [crossPole,alternatingProduct,volume,exteriorPairing,signedHermitian,
      Bool.false_eq_true,if_false,if_true,star_add,star_sub,star_mul,star_neg,star_one,
      star_involutive] <;> grind only

theorem pole_norm (face : Bool) (a b : Homogeneous) :
    signedHermitian face (crossPole face a b) (crossPole face a b) = gramDet2 face a b := by
  rw [mixed_lagrange,exteriorPairing,gramDet2,star_sub,star_mul,star_mul,diagonal_star,
    diagonal_star,← signedHermitian_swap,← signedHermitian_swap]
  grind only

def LineDomain (face : Bool) (a b c d : Homogeneous) : Prop :=
  gramDet2 face a b ≠ 0 ∧ gramDet2 face c d ≠ 0

def linePairEta (face : Bool) (a b c d : Homogeneous) : Scalar :=
  normSq (exteriorPairing face a b c d) / (gramDet2 face a b * gramDet2 face c d)

def polarLineSpread (face : Bool) (a b c d : Homogeneous) : Scalar :=
  quadrance face (crossPole face a b) (crossPole face c d)

theorem pole_pair_domain (face : Bool) (a b c d : Homogeneous)
    (hd : LineDomain face a b c d) :
    PairDomain face (crossPole face a b) (crossPole face c d) := by
  rw [PairDomain,pole_norm,pole_norm]
  exact hd

theorem normSq_star (a : Scalar) : normSq (star a)=normSq a := by
  unfold normSq
  rw [star_involutive]
  grind only

theorem exterior_modulus_eq_pole_modulus (face : Bool) (a b c d : Homogeneous) :
    linePairEta face a b c d =
      pairEta face (crossPole face a b) (crossPole face c d) := by
  rw [linePairEta,pairEta,pole_norm,pole_norm,mixed_lagrange,normSq_star]

theorem polarLineSpread_formula (face : Bool) (a b c d : Homogeneous)
    (hd : LineDomain face a b c d) :
    polarLineSpread face a b c d = 1 - linePairEta face a b c d := by
  rw [polarLineSpread,quadrance_eq_one_sub_pairEta _ _ _ (pole_pair_domain face a b c d hd),
    exterior_modulus_eq_pole_modulus]

theorem polarLineSpread_from_kernel {I : Type} (f : NativeJointSigned.Family I)
    (hf : NativeJointSigned.Specified I f) (face : Bool) (a b c d : Homogeneous)
    (hd : LineDomain face a b c d) :
    readQuadrance f.1 face (crossPole face a b) (crossPole face c d) =
      polarLineSpread face a b c d :=
  (readouts_from_kernel f hf face _ _ (pole_pair_domain face a b c d hd)).1

def scaledCrossPole (face : Bool) (s : Scalar) (a b : Homogeneous) : Homogeneous :=
  scale (star s) (crossPole face a b)

theorem scaled_riesz (face : Bool) (s : Scalar) (a b x : Homogeneous) :
    signedHermitian face x (scaledCrossPole face s a b) = s*volume a b x := by
  rw [scaledCrossPole,pairing_smul_right,star_involutive,corrected_riesz]

theorem polarLineSpread_volume_independent (face : Bool) (a b c d : Homogeneous)
    (hd : LineDomain face a b c d) (s : Scalar) (hs : s ≠ 0) :
    quadrance face (scaledCrossPole face s a b) (scaledCrossPole face s c d) =
      polarLineSpread face a b c d :=
  (readouts_rescaling face _ _ (pole_pair_domain face a b c d hd)
    (star s) (star s) (star_ne_zero hs) (star_ne_zero hs)).1

/-- The column (s,t) stands for s a + t b. -/
def combine (a b : Homogeneous) (u : Point) : Homogeneous :=
  (u.1*a.1+u.2*b.1,u.1*a.2.1+u.2*b.2.1,u.1*a.2.2+u.2*b.2.2)

theorem input_covariance (face : Bool) (a b : Homogeneous) (u v : Point) :
    crossPole face (combine a b u) (combine a b v) =
      scale (star (determinant u v)) (crossPole face a b) := by
  apply right_nondegenerate face
  intro x
  rw [corrected_riesz,pairing_smul_right,corrected_riesz,star_involutive]
  simp only [volume,determinant,combine]
  grind only

theorem polarLineSpread_basis_change (face : Bool) (a b c d : Homogeneous)
    (hd : LineDomain face a b c d) (u v w z : Point)
    (hM : determinant u v ≠ 0) (hN : determinant w z ≠ 0) :
    polarLineSpread face (combine a b u) (combine a b v) (combine c d w) (combine c d z) =
      polarLineSpread face a b c d := by
  rw [polarLineSpread,input_covariance,input_covariance]
  exact (readouts_rescaling face _ _ (pole_pair_domain face a b c d hd) _ _
    (star_ne_zero hM) (star_ne_zero hN)).1

end Concise.NativeCompletedQuadrance
