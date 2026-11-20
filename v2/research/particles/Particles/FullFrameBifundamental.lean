import Particles.ModePhaseMatrices
import Particles.ModeMatrixCoefficients
import Particles.QuarterTurnEigenframe

/-! Rectangular observables of the retained full carrier frame and tangent
frame. Their actions and seed spectrum come from actual modes. No particle or
physical-generation interpretation is asserted. -/
noncomputable section
set_option autoImplicit false
namespace Particles.FullFrameBifundamental
open Particles.UnitaryTools Particles.ModePhaseGeometry

abbrev Rect := Matrix CarrierIndex FrameIndex ℂ
abbrev Square := Matrix CarrierIndex CarrierIndex ℂ

/-- Left carrier and dual frame transport on the existing rectangular carrier. -/
def transport (A : U CarrierIndex) (B : U FrameIndex) : Rect ≃ₗ[ℂ] Rect where
  toFun Y := A.val * Y * B.val.conjTranspose
  invFun Y := A.val.conjTranspose * Y * B.val
  left_inv Y := by
    change A.val.conjTranspose * (A.val * Y * B.val.conjTranspose) * B.val = Y
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc A.val.conjTranspose A.val, show A.val.conjTranspose * A.val = 1 from A.property.1,
      Matrix.one_mul,
      show B.val.conjTranspose * B.val = 1 from B.property.1, Matrix.mul_one]
  right_inv Y := by
    change A.val * (A.val.conjTranspose * Y * B.val) * B.val.conjTranspose = Y
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc A.val A.val.conjTranspose, show A.val * A.val.conjTranspose = 1 from A.property.2,
      Matrix.one_mul,
      show B.val * B.val.conjTranspose = 1 from B.property.2, Matrix.mul_one]
  map_add' Y Z := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' z Y := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

theorem transport_mul (A C : U CarrierIndex) (B D : U FrameIndex) (Y : Rect) :
    transport A B (transport C D Y) = transport (A*C) (B*D) Y := by
  change A.val * (C.val * Y * D.val.conjTranspose) * B.val.conjTranspose =
    (A.val * C.val) * Y * (B.val * D.val).conjTranspose
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

variable (Index : Type*)

/-- A function of two frames already present in the full mode. -/
def observable (Y : Rect) (m : ModeOrbit.Orbit Index) : Rect :=
  m.val.fullFrame.val * Y * m.val.frame.val.conjTranspose

theorem observable_action (p : DeterminantComparison.Group) (Y : Rect) (m : ModeOrbit.Orbit Index) :
    observable Index Y (ModeOrbit.act Index p m) =
      p.val.1.val * observable Index Y m * p.val.2.val.conjTranspose := by
  unfold observable
  rw [ModeOrbit.act_data]
  change (p.val.1.val * m.val.fullFrame.val) * Y * (p.val.2.val * m.val.frame.val).conjTranspose = _
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem successor_frame (m : ModeOrbit.Orbit Index) :
    (ModeOrbit.successor Index m).val.frame = m.val.frame * J := by
  obtain ⟨x, rfl⟩ := (ModeOrbit.coordinatesEquiv Index).surjective m
  simp only [ModeOrbit.successor, Equiv.symm_apply_apply]
  exact frame_next_right Index x.2

/-- The seed return is forced by the actual right actions q and J. -/
def seedReturn : Rect ≃ₗ[ℂ] Rect := transport q J

theorem observable_successor (Y : Rect) (m : ModeOrbit.Orbit Index) :
    observable Index Y (ModeOrbit.successor Index m) = observable Index (seedReturn Y) m := by
  unfold observable
  rw [successor_fullFrame, successor_frame]
  change (m.val.fullFrame.val * q.val) * Y * (m.val.frame.val * J.val).conjTranspose = _
  rw [Matrix.conjTranspose_mul]
  change _ = m.val.fullFrame.val * (q.val * Y * J.val.conjTranspose) * m.val.frame.val.conjTranspose
  simp only [Matrix.mul_assoc]

theorem observable_cover (x : RankPairQuotient.Cover) (Y : Rect) (m : ModeOrbit.Orbit Index) :
    observable Index Y (ModeOrbit.act Index (RankPairQuotient.cover x) m) =
      ((x.2.2 : ℂ)^2 * star ((x.2.2 : ℂ)^3)) •
        (x.1.val.val * observable Index Y m * x.2.1.val.val.conjTranspose) := by
  rw [observable_action]
  change (((x.2.2 ^ 2 : Circle) : ℂ) • 1 * x.1.val.val) * observable Index Y m *
    ((((x.2.2 ^ 3 : Circle) : ℂ) • 1 * x.2.1.val.val).conjTranspose) = _
  simp [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]

theorem observable_weight (z : Circle) :
    (z : ℂ)^2 * star ((z : ℂ)^3) = (z : ℂ)^(-1 : ℤ) :=
  FullModeSectors.tangent_scalar_weight z

/-- The already certified unitary eigenframe of J also diagonalizes q through carrier. -/
abbrev eigenFrame := QuarterTurnEigenframe.eigenFrame
abbrev Q := QuarterTurnEigenframe.Q
abbrev eigenCarrier := SharedCarrierFrame.carrier eigenFrame
abbrev diagonalCarrier := SharedCarrierFrame.carrier Q

def diagonalization : Rect ≃ₗ[ℂ] Rect := transport eigenCarrier eigenFrame

theorem seed_intertwining (Y : Rect) :
    seedReturn (diagonalization Y) = diagonalization (transport diagonalCarrier Q Y) := by
  rw [seedReturn, diagonalization, transport_mul, transport_mul]
  have hA : q * eigenCarrier = eigenCarrier * diagonalCarrier := by
    change SharedCarrierFrame.carrier J * SharedCarrierFrame.carrier eigenFrame =
      SharedCarrierFrame.carrier eigenFrame * SharedCarrierFrame.carrier Q
    rw [← map_mul, ← map_mul, QuarterTurnEigenframe.eigenFrame_intertwines]
  rw [hA, QuarterTurnEigenframe.eigenFrame_intertwines]

/-- Phases are ordered as 1,i,-1,-i, matching the previous return convention. -/
def phaseIndex (ij : CarrierIndex × FrameIndex) : Fin 4 :=
  match ij.1 with
  | .inl i => if i = ij.2 then 0 else 2
  | .inr _ => if ij.2 = 0 then 3 else 1

def BlockIndex (k : Fin 4) := {ij : CarrierIndex × FrameIndex // phaseIndex ij = k}
abbrev Block (k : Fin 4) := BlockIndex k → ℂ
instance (k : Fin 4) : Fintype (BlockIndex k) := inferInstanceAs (Fintype {ij // phaseIndex ij = k})

def split : Rect ≃ₗ[ℂ] ((k : Fin 4) → Block k) where
  toFun Y _ ij := Y ij.val.1 ij.val.2
  invFun b i j := b (phaseIndex (i,j)) ⟨(i,j),rfl⟩
  left_inv _ := rfl
  right_inv b := by
    funext k ij
    rcases ij with ⟨ij,hij⟩
    subst k
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def decomposition : Rect ≃ₗ[ℂ] ((k : Fin 4) → Block k) := diagonalization.symm.trans split

private theorem diagonal_return_entry (Y : Rect) (i : CarrierIndex) (j : FrameIndex) :
    transport diagonalCarrier Q Y i j = FourCycleSectors.phase (phaseIndex (i,j)) * Y i j := by
  rcases i with i | i <;> fin_cases i <;> fin_cases j <;>
    norm_num [transport, diagonalCarrier, Q, QuarterTurnEigenframe.Q, SharedCarrierFrame.carrier,
      Drk.FPL.IntrinsicDeterminantLine.carrier, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two, phaseIndex, FourCycleSectors.phase,
      Complex.I_sq, neg_mul, mul_neg, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail] <;>
    ring_nf <;> norm_num [Complex.I_sq]

/-- Complete spectrum of all six existing rectangular seed coordinates. -/
theorem decomposition_return (Y : Rect) (k : Fin 4) :
    decomposition (seedReturn Y) k = FourCycleSectors.phase k • decomposition Y k := by
  obtain ⟨C, rfl⟩ := diagonalization.surjective Y
  rw [seed_intertwining]
  change split (diagonalization.symm (diagonalization (transport diagonalCarrier Q C))) k =
    FourCycleSectors.phase k • split (diagonalization.symm (diagonalization C)) k
  simp only [LinearEquiv.symm_apply_apply]
  funext ij
  change transport diagonalCarrier Q C ij.val.1 ij.val.2 =
    FourCycleSectors.phase k * C ij.val.1 ij.val.2
  rw [diagonal_return_entry, ij.property]

theorem phase_dimensions : (fun k : Fin 4 => Module.finrank ℂ (Block k)) = ![2,1,2,1] := by
  funext k
  simp only [Block, Module.finrank_pi]
  fin_cases k <;> decide

theorem nontrivial_dimensions :
    (Module.finrank ℂ (Block 2), Module.finrank ℂ (Block 1), Module.finrank ℂ (Block 3)) =
      (2,1,1) := by
  rw [congrFun phase_dimensions 2, congrFun phase_dimensions 1, congrFun phase_dimensions 3]
  rfl

/-- All six rank-one seeds are built in the calculated eigenframes. -/
def basisSeed (i : CarrierIndex) (j : FrameIndex) : Rect :=
  diagonalization (Matrix.single i j (1 : ℂ))

theorem basisSeed_nonzero (i : CarrierIndex) (j : FrameIndex) : basisSeed i j ≠ 0 := by
  intro h
  have hz : (Matrix.single i j (1 : ℂ) : Rect) = 0 :=
    diagonalization.injective (h.trans (map_zero diagonalization).symm)
  have he := congrFun (congrFun hz i) j
  simp at he

theorem basisSeed_phase (i : CarrierIndex) (j : FrameIndex) :
    seedReturn (basisSeed i j) = FourCycleSectors.phase (phaseIndex (i,j)) • basisSeed i j := by
  rw [basisSeed, seed_intertwining, ← map_smul]
  congr 1
  ext a b
  rw [diagonal_return_entry]
  by_cases ha : a = i
  · subst a
    by_cases hb : b = j
    · subst b; rfl
    · simp [Matrix.single, Ne.symm hb]
  · simp [Matrix.single, Ne.symm ha]

def rectangularSeed (k : Fin 3) : Rect :=
  basisSeed (![Sum.inl (0 : Fin 2), Sum.inr (0 : Fin 1), Sum.inr (0 : Fin 1)] k)
    (![1,1,0] k)

theorem rectangularSeed_nonzero (k : Fin 3) : rectangularSeed k ≠ 0 := basisSeed_nonzero _ _

theorem rectangularSeed_phase (k : Fin 3) :
    seedReturn (rectangularSeed k) = ModePhaseMatrices.phase k • rectangularSeed k := by
  unfold rectangularSeed
  rw [basisSeed_phase]
  congr 1
  fin_cases k <;> rfl

/-- The square formula retains an additional distinguished carrier column. -/
def squareObservable (X : Square) (m : ModeOrbit.Orbit Index) : Square :=
  m.val.fullFrame.val * X * (SharedCarrierFrame.carrier m.val.frame)⁻¹.val

def tangentSeed (X : Square) : Rect := fun i j => X i (.inl j)
def lineSeed (X : Square) : CarrierIndex → ℂ := fun i => X i (.inr 0)

theorem square_tangent (X : Square) (m : ModeOrbit.Orbit Index) :
    (fun i j => squareObservable Index X m i (.inl j)) = observable Index (tangentSeed X) m := by
  unfold squareObservable
  rw [FullModeSectors.inverse_carrier]
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_sum_type, tangentSeed, observable]

theorem square_distinguished (X : Square) (m : ModeOrbit.Orbit Index) :
    (fun i => squareObservable Index X m i (.inr 0)) = m.val.fullFrame.val.mulVec (lineSeed X) := by
  unfold squareObservable
  rw [FullModeSectors.inverse_carrier]
  funext i
  simp [Matrix.mul_apply, Fintype.sum_sum_type, lineSeed, Matrix.mulVec, dotProduct]

theorem square_distinguished_zero_iff (X : Square) (m : ModeOrbit.Orbit Index) :
    (fun i => squareObservable Index X m i (.inr 0)) = 0 ↔ lineSeed X = 0 := by
  rw [square_distinguished]
  constructor
  · intro h
    have he := congrArg (fun v => m.val.fullFrame.val.conjTranspose.mulVec v) h
    change m.val.fullFrame.val.conjTranspose.mulVec (m.val.fullFrame.val.mulVec (lineSeed X)) =
      m.val.fullFrame.val.conjTranspose.mulVec 0 at he
    rw [Matrix.mulVec_mulVec, show m.val.fullFrame.val.conjTranspose * m.val.fullFrame.val = 1 from
      m.val.fullFrame.property.1, Matrix.one_mulVec, Matrix.mulVec_zero] at he
    exact he
  · intro h
    rw [h, Matrix.mulVec_zero]

/-- In the pasted square-matrix proposal the original phase -1 seed has no
 distinguished input column. -/
theorem original_seed_zero_distinguished : lineSeed (ModePhaseMatrices.XPhase 0) = 0 := by
  funext i
  change ModePhaseMatrices.XPhase 0 i (.inr 0) = 0
  rw [ModePhaseMatrices.XPhase_matrix]
  change ModePhaseMatrices.reindex
    (ModePhaseMatrices.eigenMatrix * ModePhaseMatrices.permutationMatrix 0 * ModePhaseMatrices.unitSeed *
      (ModePhaseMatrices.permutationMatrix 0).conjTranspose * ModePhaseMatrices.eigenMatrix.conjTranspose)
    i (.inr 0) = 0
  rcases i with i | i <;> fin_cases i <;>
    norm_num [ModePhaseMatrices.reindex, ModePhaseMatrices.eigenMatrix,
      ModePhaseMatrices.permutationMatrix, ModePhaseMatrices.unitSeed, Matrix.reindex_apply,
      finSumFinEquiv, Fin.castAdd, Fin.natAdd, Fin.castLE, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Matrix.vecMul, dotProduct]

/-- The original phase i square seed has zero tangent input columns. -/
theorem original_seed_one_zero_tangent : tangentSeed (ModePhaseMatrices.XPhase 1) = 0 := by
  ext i j
  change ModePhaseMatrices.XPhase 1 i (.inl j) = 0
  rw [ModePhaseMatrices.XPhase_matrix]
  change ModePhaseMatrices.reindex
    (ModePhaseMatrices.eigenMatrix * ModePhaseMatrices.permutationMatrix 1 * ModePhaseMatrices.unitSeed *
      (ModePhaseMatrices.permutationMatrix 1).conjTranspose * ModePhaseMatrices.eigenMatrix.conjTranspose)
    i (.inl j) = 0
  rcases i with i | i <;> fin_cases i <;> fin_cases j <;>
    norm_num [ModePhaseMatrices.reindex, ModePhaseMatrices.eigenMatrix,
      ModePhaseMatrices.permutationMatrix, ModePhaseMatrices.unitSeed, Matrix.reindex_apply,
      finSumFinEquiv, Fin.castAdd, Fin.natAdd, Fin.castLE, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Matrix.vecMul, dotProduct]

/-- The original phase -i square seed likewise has zero tangent input columns. -/
theorem original_seed_two_zero_tangent : tangentSeed (ModePhaseMatrices.XPhase 2) = 0 := by
  ext i j
  change ModePhaseMatrices.XPhase 2 i (.inl j) = 0
  rw [ModePhaseMatrices.XPhase_matrix]
  change ModePhaseMatrices.reindex
    (ModePhaseMatrices.eigenMatrix * ModePhaseMatrices.permutationMatrix 2 * ModePhaseMatrices.unitSeed *
      (ModePhaseMatrices.permutationMatrix 2).conjTranspose * ModePhaseMatrices.eigenMatrix.conjTranspose)
    i (.inl j) = 0
  rcases i with i | i <;> fin_cases i <;> fin_cases j <;>
    norm_num [ModePhaseMatrices.reindex, ModePhaseMatrices.eigenMatrix,
      ModePhaseMatrices.permutationMatrix, ModePhaseMatrices.unitSeed, Matrix.reindex_apply,
      finSumFinEquiv, Fin.castAdd, Fin.natAdd, Fin.castLE, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Matrix.vecMul, dotProduct]

/-- Existing conjugacies cannot erase the nonzero square seeds. -/
theorem original_seed_nonzero (k : Fin 3) : ModePhaseMatrices.XPhase k ≠ 0 := by
  intro h
  have he := congrArg (ModeMatrixCoefficients.conjugate (ModePhaseMatrices.UPhase k).val⁻¹) h
  change ModeMatrixCoefficients.conjugate (ModePhaseMatrices.UPhase k).val⁻¹
    (ModeMatrixCoefficients.conjugate (ModePhaseMatrices.UPhase k).val ModePhaseMatrices.X0) =
      ModeMatrixCoefficients.conjugate (ModePhaseMatrices.UPhase k).val⁻¹ 0 at he
  rw [← ModeMatrixCoefficients.conjugate_mul, inv_mul_cancel,
    ModeMatrixCoefficients.conjugate_one, map_zero] at he
  exact ModePhaseMatrices.X0_ne_zero he

private theorem line_nonzero_of_zero_tangent (X : Square) (hX : X ≠ 0)
    (ht : tangentSeed X = 0) : lineSeed X ≠ 0 := by
  intro hl
  apply hX
  ext i j
  rcases j with j | j
  · exact congrFun (congrFun ht i) j
  · fin_cases j; exact congrFun hl i

theorem original_seed_one_distinguished_nonzero : lineSeed (ModePhaseMatrices.XPhase 1) ≠ 0 :=
  line_nonzero_of_zero_tangent _ (original_seed_nonzero 1) original_seed_one_zero_tangent

theorem original_seed_two_distinguished_nonzero : lineSeed (ModePhaseMatrices.XPhase 2) ≠ 0 :=
  line_nonzero_of_zero_tangent _ (original_seed_nonzero 2) original_seed_two_zero_tangent

/-- Shift the carrier eigenrow 0 to its distinguished eigenrow 2. -/
def leftShift : SU CarrierIndex :=
  conjugateSpecial eigenCarrier (ModePhaseMatrices.permutation 2)⁻¹

private theorem J_det : det FrameIndex J = 1 := by
  apply Circle.ext
  change J.val.det = 1
  norm_num [J, Matrix.det_fin_two]

/-- Rotate the frame eigenline 1 to 0, while retaining determinant one. -/
def rightShift : SU FrameIndex :=
  ⟨eigenFrame * J * eigenFrame⁻¹, by
    change det FrameIndex _ = 1
    simp [J_det]⟩

private theorem transport_conjugated (A : U CarrierIndex) (B : U FrameIndex) (Y : Rect) :
    transport (eigenCarrier * A * eigenCarrier⁻¹) (eigenFrame * B * eigenFrame⁻¹)
      (diagonalization Y) = diagonalization (transport A B Y) := by
  rw [diagonalization, transport_mul, transport_mul]
  have hA : (eigenCarrier * A * eigenCarrier⁻¹) * eigenCarrier = eigenCarrier * A := by
    simp only [mul_assoc, inv_mul_cancel, mul_one]
  have hB : (eigenFrame * B * eigenFrame⁻¹) * eigenFrame = eigenFrame * B := by
    simp only [mul_assoc, inv_mul_cancel, mul_one]
  rw [hA,hB]

private theorem leftShift_unit :
    (ModePhaseMatrices.permutation 2)⁻¹.val.val *
      (Matrix.single (.inl (0 : Fin 2)) (1 : FrameIndex) (1 : ℂ) : Rect) =
      Matrix.single (.inr (0 : Fin 1)) (1 : FrameIndex) (1 : ℂ) := by
  ext i j
  rcases i with i | i <;> fin_cases i <;> fin_cases j <;>
    norm_num [ModePhaseMatrices.permutation, ModePhaseMatrices.special,
      ModePhaseMatrices.reindex, ModePhaseMatrices.permutationMatrix,
      Matrix.reindex_apply, finSumFinEquiv, Fin.castAdd, Fin.natAdd, Fin.castLE,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sum_type,
      Fin.sum_univ_two, Matrix.single, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] <;> decide

private theorem rightShift_unit :
    (Matrix.single (.inr (0 : Fin 1)) (1 : FrameIndex) (1 : ℂ) : Rect) * J.val.conjTranspose =
      Matrix.single (.inr (0 : Fin 1)) (0 : FrameIndex) (1 : ℂ) := by
  ext i j
  rcases i with i | i <;> fin_cases i <;> fin_cases j <;>
    norm_num [J, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Matrix.single]

/-- Existing right-carrier translation supplies the first change of phase. -/
theorem seed_one_from_zero : transport leftShift.val 1 (rectangularSeed 0) = rectangularSeed 1 := by
  change transport (eigenCarrier * (ModePhaseMatrices.permutation 2)⁻¹.val * eigenCarrier⁻¹)
    1 (diagonalization (Matrix.single (.inl 0) 1 (1 : ℂ))) =
    diagonalization (Matrix.single (.inr 0) 1 (1 : ℂ))
  rw [show (1 : U FrameIndex) = eigenFrame * 1 * eigenFrame⁻¹ by simp,
    transport_conjugated]
  congr 1
  change ((ModePhaseMatrices.permutation 2)⁻¹.val.val *
    (Matrix.single (.inl (0 : Fin 2)) (1 : FrameIndex) (1 : ℂ) : Rect)) *
      (1 : Matrix FrameIndex FrameIndex ℂ).conjTranspose = _
  rw [Matrix.conjTranspose_one, Matrix.mul_one, leftShift_unit]

/-- The final change also uses the independently derived right-frame translation. -/
theorem seed_two_from_zero :
    transport leftShift.val rightShift.val (rectangularSeed 0) = rectangularSeed 2 := by
  change transport (eigenCarrier * (ModePhaseMatrices.permutation 2)⁻¹.val * eigenCarrier⁻¹)
    (eigenFrame * J * eigenFrame⁻¹) (diagonalization (Matrix.single (.inl 0) 1 (1 : ℂ))) =
    diagonalization (Matrix.single (.inr 0) 0 (1 : ℂ))
  rw [transport_conjugated]
  congr 1
  change ((ModePhaseMatrices.permutation 2)⁻¹.val.val *
    (Matrix.single (.inl (0 : Fin 2)) (1 : FrameIndex) (1 : ℂ) : Rect)) * J.val.conjTranspose = _
  rw [leftShift_unit, rightShift_unit]

end Particles.FullFrameBifundamental
