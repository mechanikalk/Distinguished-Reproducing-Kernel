import Particles.MatterDecomposition
import Particles.ScalarDescent

/-! Irreducibility is derived with two concrete unitary frame transformations.
A finite Fourier projector separates the monomials within each degree; an
explicit rational rotation connects every monomial in that degree. No
irreducibility, particle admissibility or multiplicity premise is added. -/
noncomputable section
set_option autoImplicit false
namespace Particles.MatterIrreducibility
open Particles.UnitaryTools Particles.MatterRepresentation Particles.MatterDecomposition
open Drk.FPL.CompactCubicSections Matrix

/-- One coordinate quarter-phase; its four powers separate degrees 0 through 3. -/
def phase : U FrameIndex := ⟨!![Complex.I, 0; 0, 1], by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, map_ofNat]⟩

def firstIndex (i : Fin 10) : Fin 4 :=
  ⟨firstDegree i, by fin_cases i <;> decide⟩

theorem phase_monomial (j : Fin 10) (z : Vec) :
    monomial j (phase.val.conjTranspose.mulVec z) =
      (-Complex.I)^firstDegree j * monomial j z := by
  simp [phase, monomial, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.conjTranspose_apply]
  rw [← neg_mul, mul_pow]
  ring

theorem phase_coeffTransport (c : Coeff) :
    coeffTransport phase c = fun j => (-Complex.I)^firstDegree j * c j := by
  apply synthesis_injective
  funext z
  rw [synthesis_transport]
  simp only [synthesis_apply, phase_monomial]
  apply Finset.sum_congr rfl
  intro j _
  ring

def phaseProjection (a : Fin 4) (c : Coeff) : Coeff :=
  (1/4 : ℂ) • (c + Complex.I^a.val • coeffTransport phase c +
    Complex.I^(2*a.val) • coeffTransport phase (coeffTransport phase c) +
    Complex.I^(3*a.val) • coeffTransport phase (coeffTransport phase (coeffTransport phase c)))

private theorem fourier_scalar (a b : Fin 4) :
    (1/4 : ℂ) * (1 + Complex.I^a.val * (-Complex.I)^b.val +
      Complex.I^(2*a.val) * (-Complex.I)^(2*b.val) +
      Complex.I^(3*a.val) * (-Complex.I)^(3*b.val)) = if b = a then 1 else 0 := by
  fin_cases a <;> fin_cases b <;>
    norm_num [Complex.ext_iff, pow_succ, Complex.mul_re, Complex.mul_im]

theorem phaseProjection_coordinate (a : Fin 4) (c : Coeff) (i : Fin 10) :
    phaseProjection a c i = if firstIndex i = a then c i else 0 := by
  calc
    phaseProjection a c i = ((1/4 : ℂ) * (1 + Complex.I^a.val * (-Complex.I)^(firstIndex i).val +
      Complex.I^(2*a.val) * (-Complex.I)^(2*(firstIndex i).val) +
      Complex.I^(3*a.val) * (-Complex.I)^(3*(firstIndex i).val))) * c i := by
        simp only [phaseProjection, phase_coeffTransport, Pi.smul_apply, Pi.add_apply,
          smul_eq_mul, firstIndex, _root_.pow_mul']
        ring
    _ = _ := by rw [fourier_scalar]; split <;> simp

theorem degree_first_separates (i j : Fin 10)
    (hd : degree i = degree j) (ha : firstIndex i = firstIndex j) : i = j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [degree, firstIndex, firstDegree, secondDegree] at *

def blockProjection (d a : Fin 4) (c : Block d) : Block d :=
  (1/4 : ℂ) • (c + Complex.I^a.val • blockTransport phase d c +
    Complex.I^(2*a.val) • blockTransport phase d (blockTransport phase d c) +
    Complex.I^(3*a.val) • blockTransport phase d (blockTransport phase d (blockTransport phase d c)))

theorem include_blockProjection (d a : Fin 4) (c : Block d) :
    includeBlock d (blockProjection d a c) = phaseProjection a (includeBlock d c) := by
  simp only [blockProjection, phaseProjection, map_smul, map_add, include_blockTransport]

theorem blockProjection_single (d : Fin 4) (j : BlockIndex d) (c : Block d) :
    blockProjection d (firstIndex j.val) c = c j • (Pi.single j 1 : Block d) := by
  funext i
  have h := congrFun (include_blockProjection d (firstIndex j.val) c) i.val
  rw [phaseProjection_coordinate] at h
  have he : firstIndex i.val = firstIndex j.val ↔ i = j := by
    constructor
    · intro he
      exact Subtype.ext (degree_first_separates _ _ (i.property.trans j.property.symm) he)
    · rintro rfl; rfl
  by_cases hij : i = j
  · subst i; simpa [includeBlock, j.property] using h
  · simpa [includeBlock, i.property, he, Pi.single_apply, hij] using h

theorem blockProjection_mem (d a : Fin 4) (W : Submodule ℂ (Block d))
    (hW : ∀ B c, c ∈ W → blockTransport B d c ∈ W) (c : Block d) (hc : c ∈ W) :
    blockProjection d a c ∈ W :=
  W.smul_mem _ (W.add_mem (W.add_mem (W.add_mem hc
    (W.smul_mem _ (hW phase c hc)))
    (W.smul_mem _ (hW phase _ (hW phase c hc))))
    (W.smul_mem _ (hW phase _ (hW phase _ (hW phase c hc)))))

/-- A genuine unitary rational rotation of the retained two-component frame. -/
def mixing : U FrameIndex := ⟨!![(3/5 : ℂ), -4/5; 4/5, 3/5], by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, map_ofNat]⟩

def mixingMatrix : Matrix (Fin 10) (Fin 10) ℂ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 3/5, 0, 0, -4/5, 0, 0, 0, 0, 0;
     0, 0, 9/25, 0, 0, -12/25, 0, 16/25, 0, 0;
     0, 0, 0, 27/125, 0, 0, -36/125, 0, 48/125, -64/125;
     0, 4/5, 0, 0, 3/5, 0, 0, 0, 0, 0;
     0, 0, 24/25, 0, 0, -7/25, 0, -24/25, 0, 0;
     0, 0, 0, 108/125, 0, 0, -69/125, 0, -8/125, 144/125;
     0, 0, 16/25, 0, 0, 12/25, 0, 9/25, 0, 0;
     0, 0, 0, 144/125, 0, 0, 8/125, 0, -69/125, -108/125;
     0, 0, 0, 64/125, 0, 0, 48/125, 0, 36/125, 27/125]

set_option maxHeartbeats 2000000 in
/-- The matrix is checked against the actual section pullback, not postulated. -/
theorem mixing_coeffTransport (c : Coeff) : coeffTransport mixing c = mixingMatrix.mulVec c := by
  apply synthesis_injective
  funext z
  rw [synthesis_transport]
  norm_num [synthesis_apply, mixing, mixingMatrix, monomial, firstDegree, secondDegree,
    Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Fin.sum_univ_succ, map_ofNat]
  ring

set_option maxHeartbeats 1000000 in
theorem mixing_entry_nonzero (i j : Fin 10) (h : degree i = degree j) : mixingMatrix i j ≠ 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [degree, firstDegree, secondDegree, mixingMatrix] at *

theorem include_single (d : Fin 4) (j : BlockIndex d) :
    includeBlock d (Pi.single j 1) = Pi.single j.val 1 := by
  funext i
  by_cases h : degree i = d
  · have he : (⟨i,h⟩ : BlockIndex d) = j ↔ i = j.val := Subtype.ext_iff
    simp [includeBlock, h, Pi.single_apply, he]
  · have he : i ≠ j.val := by rintro rfl; exact h j.property
    simp [includeBlock, h, he]

theorem mixing_single_coordinate (d : Fin 4) (i j : BlockIndex d) :
    blockTransport mixing d (Pi.single j 1) i = mixingMatrix i.val j.val := by
  have h := congrFun (include_blockTransport mixing d (Pi.single j 1)) i.val
  rw [include_single, mixing_coeffTransport] at h
  simpa [includeBlock, i.property, Matrix.mulVec, dotProduct, Pi.single_apply] using h

/-- Every degree block has no proper nonzero invariant complex subspace. -/
theorem block_irreducible (d : Fin 4) :
    Particles.ScalarDescent.IrreducibleAction (fun B : U FrameIndex => blockTransport B d) := by
  intro W hW
  by_cases hzero : W = ⊥
  · exact Or.inl hzero
  right
  have hex : ∃ c : Block d, c ∈ W ∧ c ≠ 0 := by
    by_contra hn
    push Not at hn
    apply hzero
    apply le_antisymm
    · intro c hc
      simp [hn c hc]
    · exact bot_le
  obtain ⟨c, hc, hn⟩ := hex
  have hj : ∃ j : BlockIndex d, c j ≠ 0 := by
    by_contra h
    push Not at h
    exact hn (funext h)
  obtain ⟨j, hj⟩ := hj
  have single_mem (v : Block d) (hv : v ∈ W) (i : BlockIndex d) (hi : v i ≠ 0) :
      Pi.single i (1 : ℂ) ∈ W := by
    have hp := blockProjection_mem d (firstIndex i.val) W hW v hv
    rw [blockProjection_single] at hp
    have hs := W.smul_mem (v i)⁻¹ hp
    simpa [smul_smul, hi] using hs
  have hjW := single_mem c hc j hj
  have hall (i : BlockIndex d) : Pi.single i (1 : ℂ) ∈ W := by
    apply single_mem (blockTransport mixing d (Pi.single j 1)) (hW mixing _ hjW) i
    rw [mixing_single_coordinate]
    exact mixing_entry_nonzero _ _ (i.property.trans j.property.symm)
  apply le_antisymm le_top
  intro v _
  have he : (∑ i : BlockIndex d, v i • (Pi.single i (1 : ℂ) : Block d)) = v := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [← he]
  exact W.sum_mem (fun i _ => W.smul_mem _ (hall i))

/-- Blocks of distinct degrees cannot be equivalent, even as vector spaces. -/
theorem blocks_not_equivalent (d e : Fin 4) (h : d ≠ e) :
    IsEmpty (Block d ≃ₗ[ℂ] Block e) :=
  ⟨fun f => distinct_block_dimensions d e h f.finrank_eq⟩

end Particles.MatterIrreducibility
