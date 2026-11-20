import Particles.FourCycleSectors
import Particles.FullModeCoordinates

/-! The phase decomposition is transported to every admitted state's actual
regenerated return. A concrete invertible eigenbasis supplies the bridge; no
spectral diagonalization or new admission condition is assumed. -/
noncomputable section
set_option autoImplicit false
namespace Particles.FourCycleBridge
open Particles.UnitaryTools Particles.MatterRepresentation Drk.FPL
open GlobalReturnSuccessor HilbertPolya.NativeReturnResolvent
open HilbertPolya.CompactReturnSpectrum

private def E : Matrix FrameIndex FrameIndex ℂ := !![1, 1; Complex.I, -Complex.I]
private def Einv : Matrix FrameIndex FrameIndex ℂ :=
  !![1/2, -Complex.I/2; 1/2, Complex.I/2]
private def Q : Matrix FrameIndex FrameIndex ℂ := !![Complex.I, 0; 0, -Complex.I]

private theorem basis_inverse : E * Einv = 1 ∧ Einv * E = 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [E, Einv, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff,
      Complex.mul_re, Complex.mul_im]

/-- A coordinate equivalence, not an additional mode or a new metric. -/
def eigenbasis : Matter ≃ₗ[ℂ] Matter where
  toFun := sectionTransport true E
  invFun := sectionTransport true Einv
  left_inv f := by
    apply Subtype.ext
    funext z
    change (f : Section) (E.conjTranspose.mulVec (Einv.conjTranspose.mulVec z)) = _
    rw [Matrix.mulVec_mulVec, ← Matrix.conjTranspose_mul, basis_inverse.2,
      Matrix.conjTranspose_one, Matrix.one_mulVec]
  right_inv f := by
    apply Subtype.ext
    funext z
    change (f : Section) (Einv.conjTranspose.mulVec (E.conjTranspose.mulVec z)) = _
    rw [Matrix.mulVec_mulVec, ← Matrix.conjTranspose_mul, basis_inverse.1,
      Matrix.conjTranspose_one, Matrix.one_mulVec]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem sectionReturn_pullback (f : Matter) (z : FrameIndex → ℂ) :
    (FourCycleSectors.sectionReturn f : Section) z = (f : Section) (quarterInverse z) := by
  obtain ⟨c, rfl⟩ := coordinates.surjective f
  change (coordinates (coefficientQuarter (coordinates.symm (coordinates c))) : Section) z = _
  rw [coordinates.symm_apply_apply, coordinates_apply, coordinates_apply]
  exact synthesis_quarter_pullback c z

private theorem sectionReturn_eq (f : Matter) :
    FourCycleSectors.sectionReturn f = sectionTransport true Q f := by
  apply Subtype.ext
  funext z
  rw [sectionReturn_pullback]
  change (f : Section) (quarterInverse z) = (f : Section) (Q.conjTranspose.mulVec z)
  apply congrArg (fun v : FrameIndex → ℂ => (f : Section) v)
  funext i
  fin_cases i <;>
    simp [quarterInverse, Q, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem basis_intertwines :
    (!![0, 1; -1, 0] : Matrix FrameIndex FrameIndex ℂ) * E = E * Q := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [E, Q, Matrix.mul_apply, Fin.sum_univ_two]

theorem canonical_intertwining (f : Matter) :
    sectionTransport true !![0, 1; -1, 0] (eigenbasis f) =
      eigenbasis (FourCycleSectors.sectionReturn f) := by
  rw [sectionReturn_eq]
  apply Subtype.ext
  funext z
  change (f : Section) (E.conjTranspose.mulVec ((!![0, 1; -1, 0] : Matrix FrameIndex FrameIndex ℂ).conjTranspose.mulVec z)) =
    (f : Section) (Q.conjTranspose.mulVec (E.conjTranspose.mulVec z))
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.conjTranspose_mul,
    ← Matrix.conjTranspose_mul, basis_intertwines]

variable (Index : Type*)

def diagonalization (s : AdmittedAction.AdmittedState true Index) : Matter ≃ₗ[ℂ] Matter :=
  eigenbasis.trans (transport (ModeReconstruction.frame true Index s))

/-- The calculated spectrum belongs to every admitted state's actual return. -/
theorem actual_intertwining (s : AdmittedAction.AdmittedState true Index) (f : Matter) :
    returnOperator s.val (diagonalization Index s f) =
      diagonalization Index s (FourCycleSectors.sectionReturn f) := by
  change returnOperator s.val
    (sectionTransport true (CarriedAnchorFrame.frame s.val.phase s.val.direction) (eigenbasis f)) = _
  rw [returnOperator_frame_intertwining s.val s.property, canonical_intertwining]
  rfl

def actualDecomposition (s : AdmittedAction.AdmittedState true Index) :
    Matter ≃ₗ[ℂ] ((k : Fin 4) → FourCycleSectors.Block k) :=
  (diagonalization Index s).symm.trans FourCycleSectors.decomposition

theorem actual_decomposition_return (s : AdmittedAction.AdmittedState true Index)
    (f : Matter) (k : Fin 4) :
    actualDecomposition Index s (returnOperator s.val f) k =
      FourCycleSectors.phase k • actualDecomposition Index s f k := by
  obtain ⟨g, rfl⟩ := (diagonalization Index s).surjective f
  rw [actual_intertwining]
  change FourCycleSectors.decomposition ((diagonalization Index s).symm
    (diagonalization Index s (FourCycleSectors.sectionReturn g))) k = _
  rw [LinearEquiv.symm_apply_apply]
  simpa only [actualDecomposition, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] using
    FourCycleSectors.decomposition_return g k

end Particles.FourCycleBridge
