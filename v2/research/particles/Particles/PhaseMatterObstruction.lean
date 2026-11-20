import Particles.FullModeCycle
import Particles.ModeMatrixCoefficients
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! Obstructions to treating the distinct nontrivial return phases as copies
of one representation. Intertwining is tested against a symmetry already
present in the comparison group, rather than an independently supplied action. -/
noncomputable section
set_option autoImplicit false
namespace Particles.PhaseMatterObstruction
open Particles.UnitaryTools Particles.FullModeCoordinates Particles.FullModeCycle

variable (Index : Type*) (R : U FrameIndex)

abbrev Sector (z : ℂ) := Module.End.eigenspace (operator Index R) z

/-- Every nontrivial phase has zero placement because the actual cycle retains it. -/
theorem placement_zero {z : ℂ} (hz : z ≠ 1) (v : Sector Index R z) :
    v.val.1 = 0 := by
  have hv := Module.End.mem_eigenspace_iff.mp v.property
  have h : v.val.1 = z • v.val.1 := congrArg Prod.fst hv
  have hzero : (1 - z) • v.val.1 = 0 := by
    rw [sub_smul, one_smul, ← h, sub_self]
  exact (smul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr (Ne.symm hz))

/-- On these sectors the already constructed shared comparison symmetry is
exactly the same scalar as the generated return. -/
theorem comparison_on_sector {z : ℂ} (hz : z ≠ 1) (v : Sector Index R z) :
    representation Index (DeterminantComparison.shared R) v.val = z • v.val := by
  have he : representation Index (DeterminantComparison.shared R) v.val =
      operator Index R v.val := by
    apply Prod.ext
    · change (SharedCarrierFrame.carrier R).val * v.val.1 *
        (SharedCarrierFrame.carrier R)⁻¹.val = v.val.1
      rw [placement_zero Index R hz v, mul_zero, zero_mul]
    · rfl
  exact he.trans (Module.End.mem_eigenspace_iff.mp v.property)

/-- The restriction is induced by the existing comparison representation. -/
def phaseSymmetry {z : ℂ} (hz : z ≠ 1) : Sector Index R z →ₗ[ℂ] Sector Index R z where
  toFun v := ⟨representation Index (DeterminantComparison.shared R) v.val, by
    rw [comparison_on_sector Index R hz]
    exact (Sector Index R z).smul_mem z v.property⟩
  map_add' v w := Subtype.ext (map_add _ _ _)
  map_smul' a v := Subtype.ext (map_smul _ _ _)

theorem phaseSymmetry_eq_smul {z : ℂ} (hz : z ≠ 1) (v : Sector Index R z) :
    phaseSymmetry Index R hz v = z • v :=
  Subtype.ext (comparison_on_sector Index R hz v)

/-- The shared return preserves the actual tangent return by conjugation. -/
theorem witness_preserves_return :
    (DeterminantComparison.shared R).val.2 * R *
      (DeterminantComparison.shared R).val.2⁻¹ = R := by
  change R * R * R⁻¹ = R
  rw [mul_assoc, mul_inv_cancel, mul_one]

/-- Any map intertwining this one existing symmetry between distinct nontrivial
phases must vanish. In particular, a full symmetry intertwiner must vanish.
No finite content index or nonempty-content premise is used. -/
theorem intertwiner_zero {z w : ℂ} (hz : z ≠ 1) (hw : w ≠ 1) (hzw : z ≠ w)
    (L : Sector Index R z →ₗ[ℂ] Sector Index R w)
    (hL : ∀ v, L (phaseSymmetry Index R hz v) = phaseSymmetry Index R hw (L v)) :
    L = 0 := by
  apply LinearMap.ext
  intro v
  have h := hL v
  rw [phaseSymmetry_eq_smul, phaseSymmetry_eq_smul, map_smul] at h
  have hzero : (z - w) • L v = 0 :=
    (sub_smul z w (L v)).trans (sub_eq_zero.mpr h)
  exact (smul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hzw)

/-- An equivalent nonzero representation cannot intertwine distinct phase characters. -/
theorem no_nonzero_equivalence {z w : ℂ} (hz : z ≠ 1) (hw : w ≠ 1) (hzw : z ≠ w)
    (v : Sector Index R z) (hv : v ≠ 0)
    (e : Sector Index R z ≃ₗ[ℂ] Sector Index R w)
    (he : ∀ u, e (phaseSymmetry Index R hz u) = phaseSymmetry Index R hw (e u)) : False := by
  have h := intertwiner_zero Index R hz hw hzw e.toLinearMap he
  have hzv : e v = 0 := LinearMap.congr_fun h v
  exact hv (e.injective (hzv.trans (map_zero e).symm))

/-- The mode's own two generated returns form an existing comparison symmetry. -/
def generatedComparison (m : ModeOrbit.Orbit Index) : DeterminantComparison.Group :=
  ⟨(m.val.carrierReturn, m.val.tangentReturn), by
    apply (DeterminantComparison.mem_group _).mpr
    obtain ⟨x, rfl⟩ := (ModeOrbit.coordinatesEquiv Index).surjective m
    change det CarrierIndex (x.1.val * ModeReconstruction.carrierReturn true Index x.2 *
      x.1.val⁻¹) = det FrameIndex (ModeReconstruction.tangentReturn true Index x.2)
    simp [ModeReconstruction.carrierReturn, mul_assoc]⟩

theorem generatedComparison_frame (m : ModeOrbit.Orbit Index) :
    (generatedComparison Index m).val.2 =
      ModeReconstruction.tangentReturn true Index (state Index m) := by
  obtain ⟨x, rfl⟩ := (ModeOrbit.coordinatesEquiv Index).surjective m
  simp only [state, Equiv.symm_apply_apply]
  rfl

/-- This witness preserves both return slots, including a transported placement. -/
theorem generatedComparison_preserves_returns (m : ModeOrbit.Orbit Index) :
    (ModeTransport.split true Index (generatedComparison Index m).val m.val).carrierReturn =
      m.val.carrierReturn ∧
    (ModeTransport.split true Index (generatedComparison Index m).val m.val).tangentReturn =
      m.val.tangentReturn := by
  constructor
  · change m.val.carrierReturn * m.val.carrierReturn * m.val.carrierReturn⁻¹ = _
    rw [mul_assoc, mul_inv_cancel, mul_one]
  · change m.val.tangentReturn * m.val.tangentReturn * m.val.tangentReturn⁻¹ = _
    rw [mul_assoc, mul_inv_cancel, mul_one]

/-- The carrier component is irrelevant on a nontrivial phase, whose placement
vanishes; the mode's actual return pair therefore detects its phase character. -/
theorem generatedComparison_on_sector (m : ModeOrbit.Orbit Index) {z : ℂ}
    (hz : z ≠ 1)
    (v : Sector Index (ModeReconstruction.tangentReturn true Index (state Index m)) z) :
    representation Index (generatedComparison Index m) v.val = z • v.val := by
  have he : representation Index (generatedComparison Index m) v.val =
      operator Index (ModeReconstruction.tangentReturn true Index (state Index m)) v.val := by
    apply Prod.ext
    · change _ * v.val.1 * _ = v.val.1
      rw [placement_zero Index _ hz v, mul_zero, zero_mul]
    · apply Prod.ext
      · change (generatedComparison Index m).val.2.val * v.val.2.1 = _
        rw [generatedComparison_frame]
        rfl
      · funext i
        change MatterRepresentation.transport (generatedComparison Index m).val.2 (v.val.2.2 i) = _
        rw [generatedComparison_frame]
        rfl
  exact he.trans (Module.End.mem_eigenspace_iff.mp v.property)

private def eigenMarker (z : ℂ) : Frame := !![1, 0; z, 0]

private theorem canonical_eigenMarker (z : ℂ) (hz : z * z = -1) :
    (!![0, 1; -1, 0] : Frame) * eigenMarker z = z • eigenMarker z := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eigenMarker, Matrix.mul_apply, Fin.sum_univ_two, hz]

/-- A nonzero phase vector furnished by the existing frame, even with no content slots. -/
def eigenFrame (s : AdmittedAction.AdmittedState true Index) (z : ℂ) : Frame :=
  (ModeReconstruction.frame true Index s).val * eigenMarker z

theorem return_eigenFrame (s : AdmittedAction.AdmittedState true Index) (z : ℂ)
    (hz : z * z = -1) :
    (ModeReconstruction.tangentReturn true Index s).val * eigenFrame Index s z =
      z • eigenFrame Index s z := by
  have hRF : (ModeReconstruction.tangentReturn true Index s).val *
      (ModeReconstruction.frame true Index s).val =
      (ModeReconstruction.frame true Index s).val * (!![0, 1; -1, 0] : Frame) := by
    change Drk.FPL.GlobalReturnSuccessor.stateGenerator s.val * _ = _
    rw [HilbertPolya.NativeReturnResolvent.stateGenerator_eq_frame_quarter]
    change ((_ * _) * (ModeReconstruction.frame true Index s).val.conjTranspose) *
      (ModeReconstruction.frame true Index s).val = _
    rw [mul_assoc, show (ModeReconstruction.frame true Index s).val.conjTranspose *
      (ModeReconstruction.frame true Index s).val = 1 from
      (ModeReconstruction.frame true Index s).property.1, mul_one]
    rfl
  unfold eigenFrame
  rw [← mul_assoc, hRF, mul_assoc, canonical_eigenMarker z hz, Matrix.mul_smul]

theorem eigenFrame_ne_zero (s : AdmittedAction.AdmittedState true Index) (z : ℂ) :
    eigenFrame Index s z ≠ 0 := by
  intro h
  have hc := congrArg (fun M : Frame => (ModeReconstruction.frame true Index s).val.conjTranspose * M) h
  change (ModeReconstruction.frame true Index s).val.conjTranspose *
    ((ModeReconstruction.frame true Index s).val * eigenMarker z) =
      (ModeReconstruction.frame true Index s).val.conjTranspose * 0 at hc
  rw [← mul_assoc, show (ModeReconstruction.frame true Index s).val.conjTranspose *
      (ModeReconstruction.frame true Index s).val = 1 from
      (ModeReconstruction.frame true Index s).property.1, one_mul, mul_zero] at hc
  have he := congrFun (congrFun hc 0) 0
  norm_num [eigenMarker] at he

def frameWitness (s : AdmittedAction.AdmittedState true Index) (z : ℂ)
    (hz : z * z = -1) :
    Sector Index (ModeReconstruction.tangentReturn true Index s) z :=
  ⟨(0, eigenFrame Index s z, 0), Module.End.mem_eigenspace_iff.mpr (by
    apply Prod.ext
    · simp only [operator, LinearMap.coe_mk, AddHom.coe_mk, Prod.smul_fst, smul_zero]
    · apply Prod.ext
      · exact return_eigenFrame Index s z hz
      · funext i
        exact (map_zero (MatterRepresentation.transport _)).trans (smul_zero z).symm)⟩

theorem frameWitness_ne_zero (s : AdmittedAction.AdmittedState true Index) (z : ℂ)
    (hz : z * z = -1) : frameWitness Index s z hz ≠ 0 := by
  intro h
  have he := congrArg (fun v : Sector Index (ModeReconstruction.tangentReturn true Index s) z =>
    v.val.2.1) h
  exact eigenFrame_ne_zero Index s z he

/-- Even the two equally sized imaginary phase carriers cannot be equivalent
while respecting their already present return symmetry. This holds for empty,
finite, or infinite content indices. -/
theorem imaginary_phases_inequivalent (s : AdmittedAction.AdmittedState true Index)
    (e : Sector Index (ModeReconstruction.tangentReturn true Index s) Complex.I ≃ₗ[ℂ]
      Sector Index (ModeReconstruction.tangentReturn true Index s) (-Complex.I))
    (he : ∀ u, e (phaseSymmetry Index _ (by norm_num [Complex.ext_iff]) u) =
      phaseSymmetry Index _ (by norm_num [Complex.ext_iff]) (e u)) : False := by
  exact no_nonzero_equivalence Index _ (by norm_num [Complex.ext_iff]) (by norm_num [Complex.ext_iff]) (by norm_num [Complex.ext_iff])
    (frameWitness Index s Complex.I (by norm_num [Complex.ext_iff]))
    (frameWitness_ne_zero Index s Complex.I (by norm_num [Complex.ext_iff])) e he

/-- The negative real phase cannot occur in the frame coordinates, because
squaring the generated tangent return gives minus the identity. -/
theorem negative_sector_frame_zero (s : AdmittedAction.AdmittedState true Index)
    (v : Sector Index (ModeReconstruction.tangentReturn true Index s) (-1)) :
    v.val.2.1 = 0 := by
  have h := congrArg (fun x : Space Index => x.2.1)
    (Module.End.mem_eigenspace_iff.mp v.property)
  change (ModeReconstruction.tangentReturn true Index s).val * v.val.2.1 =
    (-1 : ℂ) • v.val.2.1 at h
  rw [neg_one_smul] at h
  have he : -v.val.2.1 = v.val.2.1 := by
    calc
      -v.val.2.1 = ((ModeReconstruction.tangentReturn true Index s).val *
        (ModeReconstruction.tangentReturn true Index s).val) * v.val.2.1 := by
          rw [return_square]; simp
      _ = (ModeReconstruction.tangentReturn true Index s).val *
        ((ModeReconstruction.tangentReturn true Index s).val * v.val.2.1) := mul_assoc _ _ _
      _ = v.val.2.1 := by rw [h, Matrix.mul_neg, h]; exact neg_neg _
  ext i j
  have hij := congrFun (congrFun he i) j
  change -v.val.2.1 i j = v.val.2.1 i j at hij
  have hz : (2 : ℂ) * v.val.2.1 i j = 0 := by linear_combination -hij
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num [Complex.ext_iff])

/-- With no retained content slots, the negative real phase is absent. The
imaginary phase witnesses above still exist, so this edge case is not uniform. -/
theorem empty_content_negative_sector_zero [IsEmpty Index]
    (s : AdmittedAction.AdmittedState true Index)
    (v : Sector Index (ModeReconstruction.tangentReturn true Index s) (-1)) : v = 0 := by
  apply Subtype.ext
  apply Prod.ext
  · exact placement_zero Index _ (by norm_num [Complex.ext_iff]) v
  · apply Prod.ext
    · exact negative_sector_frame_zero Index s v
    · funext i; exact isEmptyElim i

/-- The restriction of the actual placed return-pair comparison symmetry. -/
def generatedPhaseSymmetry (m : ModeOrbit.Orbit Index) {z : ℂ} (hz : z ≠ 1) :
    Sector Index (ModeReconstruction.tangentReturn true Index (state Index m)) z →ₗ[ℂ]
      Sector Index (ModeReconstruction.tangentReturn true Index (state Index m)) z where
  toFun v := ⟨representation Index (generatedComparison Index m) v.val, by
    rw [generatedComparison_on_sector Index m hz]
    exact (Sector Index _ z).smul_mem z v.property⟩
  map_add' v w := Subtype.ext (map_add _ _ _)
  map_smul' a v := Subtype.ext (map_smul _ _ _)

theorem generatedPhaseSymmetry_eq (m : ModeOrbit.Orbit Index) {z : ℂ} (hz : z ≠ 1) :
    generatedPhaseSymmetry Index m hz =
      phaseSymmetry Index (ModeReconstruction.tangentReturn true Index (state Index m)) hz := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  exact (generatedComparison_on_sector Index m hz v).trans
    (comparison_on_sector Index _ hz v).symm

/-- The two imaginary phase fibers are inequivalent under a symmetry preserving
both actual generated returns, for every full mode and every content index. -/
theorem placed_imaginary_phases_inequivalent (m : ModeOrbit.Orbit Index)
    (e : Sector Index (ModeReconstruction.tangentReturn true Index (state Index m)) Complex.I ≃ₗ[ℂ]
      Sector Index (ModeReconstruction.tangentReturn true Index (state Index m)) (-Complex.I))
    (he : ∀ u, e (generatedPhaseSymmetry Index m (by norm_num [Complex.ext_iff]) u) =
      generatedPhaseSymmetry Index m (by norm_num [Complex.ext_iff]) (e u)) : False := by
  apply imaginary_phases_inequivalent Index (state Index m) e
  intro u
  simpa only [generatedPhaseSymmetry_eq] using he u


/-- Each actual successor is the action of the mode's own generated comparison
pair. The group element depends on the mode; this does not assert that the
successor is one globally fixed comparison transformation. -/
theorem successor_eq_generated_action (m : ModeOrbit.Orbit Index) :
    ModeOrbit.successor Index m = ModeOrbit.act Index (generatedComparison Index m) m := by
  obtain ⟨x, rfl⟩ := (ModeOrbit.coordinatesEquiv Index).surjective m
  simp only [ModeOrbit.successor, ModeOrbit.act, Equiv.symm_apply_apply]
  apply congrArg (ModeOrbit.coordinatesEquiv Index)
  apply Prod.ext
  · apply Subtype.ext
    change x.1.val =
      (x.1.val * ModeReconstruction.carrierReturn true Index x.2 * x.1.val⁻¹) *
        x.1.val * (SharedCarrierFrame.carrier (ModeReconstruction.tangentReturn true Index x.2))⁻¹
    change x.1.val =
      (x.1.val * SharedCarrierFrame.carrier (ModeReconstruction.tangentReturn true Index x.2) * x.1.val⁻¹) *
        x.1.val * (SharedCarrierFrame.carrier (ModeReconstruction.tangentReturn true Index x.2))⁻¹
    simp only [mul_assoc, inv_mul_cancel, mul_inv_cancel, mul_one]
  · exact FullModeCycle.nextState_eq_return_move Index x.2

/-- A comparison-invariant observable is necessarily fixed by the actual
successor, even though that successor depends on the current mode. -/
theorem invariant_function_successor (f : ModeOrbit.Orbit Index → ℂ)
    (hf : ∀ (p : DeterminantComparison.Group) m, f (ModeOrbit.act Index p m) = f m)
    (m : ModeOrbit.Orbit Index) :
    f (ModeOrbit.successor Index m) = f m := by
  rw [successor_eq_generated_action]
  exact hf _ _

/-- Consequently no nonzero comparison-invariant observable has a nontrivial
actual successor character. -/
theorem invariant_nontrivial_phase_zero (f : ModeOrbit.Orbit Index → ℂ) (z : ℂ)
    (hz : z ≠ 1)
    (hf : ∀ (p : DeterminantComparison.Group) m, f (ModeOrbit.act Index p m) = f m)
    (hp : ∀ m, f (ModeOrbit.successor Index m) = z * f m) : f = 0 := by
  funext m
  have h : f m = z * f m := (invariant_function_successor Index f hf m).symm.trans (hp m)
  have hzero : (1 - z) * f m = 0 := by
    rw [sub_mul, one_mul, ← h, sub_self]
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr (Ne.symm hz))

/-- The constant cubic monomial already belongs to the original kernel-derived
Matter carrier. It is a derived vector, not an additional state field. -/
def constantMatter : MatterRepresentation.Matter :=
  MatterRepresentation.coordinates (Pi.single (0 : Fin 10) (1 : ℂ))

theorem constantMatter_apply (z : Drk.FPL.CompactCubicSections.Vec) :
    (constantMatter : Drk.FPL.GlobalReturnSuccessor.Section) z = 1 := by
  rw [constantMatter, MatterRepresentation.coordinates_apply]
  simp [Drk.FPL.CompactCubicSections.synthesis_apply, Pi.single_apply,
    Drk.FPL.CompactCubicSections.monomial, Drk.FPL.CompactCubicSections.firstDegree,
    Drk.FPL.CompactCubicSections.secondDegree]

theorem constantMatter_ne_zero : constantMatter ≠ 0 := by
  intro h
  have he := congrArg (fun f : MatterRepresentation.Matter =>
    (f : Drk.FPL.GlobalReturnSuccessor.Section) 0) h
  change (constantMatter : Drk.FPL.GlobalReturnSuccessor.Section) 0 = 0 at he
  rw [constantMatter_apply] at he
  exact one_ne_zero he

theorem constantMatter_fixed (p : DeterminantComparison.Group) :
    MatterRepresentation.comparisonRepresentation p constantMatter = constantMatter := by
  apply Subtype.ext
  funext z
  change (constantMatter : Drk.FPL.GlobalReturnSuccessor.Section)
      (p.val.2.val.conjTranspose.mulVec z) = _
  rw [constantMatter_apply, constantMatter_apply]

/-- The original Matter representation cannot be embedded equivariantly into
one nontrivial successor-character function space: its already existing
constant vector would have to vanish. This holds for every content index. -/
theorem original_matter_no_nontrivial_phase_embedding (z : ℂ) (hz : z ≠ 1)
    (L : MatterRepresentation.Matter →ₗ[ℂ] (ModeOrbit.Orbit Index → ℂ))
    (he : ∀ (p : DeterminantComparison.Group) f,
      L (MatterRepresentation.comparisonRepresentation p f) =
        ModeMatrixCoefficients.functionAction Index p (L f))
    (hp : ∀ f m, L f (ModeOrbit.successor Index m) = z * L f m) :
    ¬ Function.Injective L := by
  intro hL
  have hfixed : ∀ (p : DeterminantComparison.Group) m,
      L constantMatter (ModeOrbit.act Index p m) = L constantMatter m := by
    intro p m
    have h := congrFun (he p⁻¹ constantMatter) m
    rw [constantMatter_fixed] at h
    change L constantMatter m = L constantMatter (ModeOrbit.act Index (p⁻¹)⁻¹ m) at h
    rw [inv_inv] at h
    exact h.symm
  have hzL := invariant_nontrivial_phase_zero Index (L constantMatter) z hz hfixed (hp constantMatter)
  exact constantMatter_ne_zero (hL (hzL.trans (map_zero L).symm))

end Particles.PhaseMatterObstruction
