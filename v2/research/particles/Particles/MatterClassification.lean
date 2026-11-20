import Particles.MatterIrreducibility
import Particles.MatterWeights
import HilbertPolya.NativeRadialSymbol

/-! Classification of the linear section content carried by the existing modes.
This is a classification of that constructed representation, not a postulated
matter multiplet list or an identification with physical particles. -/
noncomputable section
set_option autoImplicit false
namespace Particles.MatterClassification
open Particles.UnitaryTools Particles.MatterRepresentation Particles.MatterDecomposition
open Particles.MatterIrreducibility Particles.MatterWeights
open Drk.FPL.CompactCubicSections

/-- Restricting to the determinant-one frame group preserves irreducibility.
The previously constructed cover supplies scalar-times-SU(2) factorization. -/
theorem block_su_irreducible (d : Fin 4) :
    Particles.ScalarDescent.IrreducibleAction
      (fun B : SU FrameIndex => blockTransport B.val d) := by
  intro W hW
  apply block_irreducible d W
  intro B c hc
  obtain ⟨x, hx⟩ := RankPairQuotient.cover_surjective (DeterminantComparison.shared B)
  have hB := congrArg (fun p : DeterminantComparison.Group => p.val.2) hx
  change scalar FrameIndex (x.2.2 ^ 3) * x.2.1.val = B at hB
  rw [← hB, blockTransport_mul, scalar_blockTransport]
  exact W.smul_mem _ (hW x.2.1 c hc)

theorem block_nonzero (d : Fin 4) : 0 < Module.finrank ℂ (Block d) := by
  rw [block_dimensions]
  omega

/-- Representation equivalence, including the actual transported action. -/
def EquivalentBlocks (d e : Fin 4) : Prop :=
  ∃ T : Block d ≃ₗ[ℂ] Block e,
    ∀ (B : U FrameIndex) (c : Block d), T (blockTransport B d c) = blockTransport B e (T c)

theorem equivalent_blocks_iff (d e : Fin 4) : EquivalentBlocks d e ↔ d = e := by
  constructor
  · rintro ⟨T, _⟩
    by_contra h
    exact (blocks_not_equivalent d e h).false T
  · rintro rfl
    exact ⟨LinearEquiv.refl ℂ _, fun _ _ => rfl⟩

/-- Count the occurrences equivalent to a given block in the derived decomposition. -/
def multiplicity (d : Fin 4) : ℕ := by
  classical
  exact (Finset.univ.filter (fun e : Fin 4 => EquivalentBlocks e d)).card

theorem multiplicity_one (d : Fin 4) : multiplicity d = 1 := by
  classical
  simp only [multiplicity, equivalent_blocks_iff]
  have he : (Finset.univ.filter (fun e : Fin 4 => e = d)) = {d} := by
    ext e
    simp
  rw [he]
  simp

/-- Every actual retained index carries the same decomposition; its count is not selected. -/
def indexedMultiplicity (Index : Type*) [Fintype Index] (d : Fin 4) : ℕ := by
  classical
  exact (Finset.univ.filter (fun p : Index × Fin 4 => EquivalentBlocks p.2 d)).card

theorem indexed_multiplicity (Index : Type*) [Fintype Index] (d : Fin 4) :
    indexedMultiplicity Index d = Fintype.card Index := by
  classical
  simp only [indexedMultiplicity, equivalent_blocks_iff]
  have he : (Finset.univ.filter (fun p : Index × Fin 4 => p.2 = d)) =
      Finset.univ ×ˢ {d} := by
    ext p
    rcases p with ⟨i, e⟩
    simp [eq_comm]
  rw [he, Finset.card_product]
  simp

/-- The exact degree projections used to calculate the radial observables reappear here. -/
theorem existing_degree_filter (d : Fin 4) (c : Coeff) :
    includeBlock d (split c d) = HilbertPolya.NativeRadialSymbol.degreeFilter d c := by
  funext i
  have h : degree i = d ↔ firstDegree i + secondDegree i = d.val := by
    exact Fin.ext_iff
  simp [includeBlock, split, HilbertPolya.NativeRadialSymbol.degreeFilter, h]

def modeDecomposition (Index : Type*) (m : ModeOrbit.Orbit Index) :
    Index → (d : Fin 4) → Block d :=
  indexedDecomposition Index (contents Index m)

/-- This representation contains exactly all possible existing mode content. -/
theorem modeDecomposition_surjective (Index : Type*) :
    Function.Surjective (modeDecomposition Index) :=
  (indexedDecomposition Index).surjective.comp (contents_surjective Index)

theorem modeDecomposition_equivariant (Index : Type*) (p : DeterminantComparison.Group)
    (m : ModeOrbit.Orbit Index) (i : Index) (d : Fin 4) :
    modeDecomposition Index (ModeOrbit.act Index p m) i d =
      blockTransport p.val.2 d (modeDecomposition Index m i d) := by
  change decomposition (contents Index (ModeOrbit.act Index p m) i) d = _
  rw [contents_equivariant]
  exact decomposition_equivariant p.val.2 (contents Index m i) d

/-- The existing normalized successor uses this same matter transport. -/
theorem nextState_content (Index : Type*) (s : Particles.AdmittedAction.AdmittedState true Index)
    (i : Index) :
    (ModeReconstruction.nextState true Index s).val.content i =
      transport (ModeReconstruction.tangentReturn true Index s) (s.val.content i) := rfl

theorem nextState_decomposition (Index : Type*)
    (s : Particles.AdmittedAction.AdmittedState true Index) (i : Index) (d : Fin 4) :
    decomposition ((ModeReconstruction.nextState true Index s).val.content i) d =
      blockTransport (ModeReconstruction.tangentReturn true Index s) d
        (decomposition (s.val.content i) d) := by
  rw [nextState_content]
  exact decomposition_equivariant _ _ _

/-- The derived count is ten, so this content is not a 15- or 16-component matter list. -/
theorem matter_dimension_excludes_table :
    Module.finrank ℂ Matter ≠ 15 ∧ Module.finrank ℂ Matter ≠ 16 := by
  rw [matter_finrank]
  decide

/-- Joint endpoint: exhaustive equivariant decomposition, irreducible distinct
blocks, one occurrence each, and computed covering-circle weights. -/
theorem block_classification (d : Fin 4) :
    Module.finrank ℂ (Block d) = d.val + 1 ∧
    Particles.ScalarDescent.IrreducibleAction (fun B : U FrameIndex => blockTransport B d) ∧
    multiplicity d = 1 ∧
    Particles.ChargeArithmetic.centralCongruence 0 d.val (integerWeight d) :=
  ⟨block_dimensions d, block_irreducible d, multiplicity_one d, weight_descent d⟩

end Particles.MatterClassification
