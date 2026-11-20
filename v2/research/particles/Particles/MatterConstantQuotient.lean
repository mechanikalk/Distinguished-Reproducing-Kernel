import Particles.PhaseMatterObstruction
import Particles.MatterDecomposition
import Particles.MatterWeights
import Mathlib.LinearAlgebra.Isomorphisms

/-! The actual quotient of the kernel-derived section representation by its
already proved invariant constant line. Its surviving degree blocks are computed
from the existing coordinates; no new carrier or action is assumed. -/
noncomputable section
set_option autoImplicit false
namespace Particles.MatterConstantQuotient
open Particles.UnitaryTools Particles.MatterRepresentation Particles.MatterDecomposition
open Particles.PhaseMatterObstruction
open Drk.FPL.CompactCubicSections

/-- The line of the existing constant section. -/
def constantLine : Submodule ℂ Matter := Submodule.span ℂ {constantMatter}

abbrev Reduced := Matter ⧸ constantLine

def quotientMap : Matter →ₗ[ℂ] Reduced := constantLine.mkQ

theorem quotientMap_surjective : Function.Surjective quotientMap :=
  constantLine.mkQ_surjective

theorem quotientMap_eq_zero_iff (f : Matter) :
    quotientMap f = 0 ↔ ∃ z : ℂ, z • constantMatter = f := by
  change Submodule.Quotient.mk f = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  exact Submodule.mem_span_singleton

@[simp] theorem quotientMap_constant : quotientMap constantMatter = 0 :=
  (quotientMap_eq_zero_iff _).mpr ⟨1, one_smul _ _⟩

theorem transport_constant (B : U FrameIndex) : transport B constantMatter = constantMatter :=
  constantMatter_fixed (DeterminantComparison.shared B)

theorem constantLine_invariant (B : U FrameIndex) :
    constantLine ≤ constantLine.comap (transport B).toLinearMap := by
  intro f hf
  obtain ⟨z, rfl⟩ := (Submodule.mem_span_singleton.mp hf)
  change transport B (z • constantMatter) ∈ constantLine
  rw [map_smul, transport_constant]
  exact Submodule.smul_mem _ z (Submodule.subset_span (Set.mem_singleton _))

/-- The frame action descends through the proved invariant line. -/
def frameAction (B : U FrameIndex) : Reduced →ₗ[ℂ] Reduced :=
  constantLine.mapQ constantLine (transport B).toLinearMap (constantLine_invariant B)

@[simp] theorem quotientMap_frameAction (B : U FrameIndex) (f : Matter) :
    frameAction B (quotientMap f) = quotientMap (transport B f) := rfl

theorem frameAction_one (v : Reduced) : frameAction 1 v = v := by
  obtain ⟨f, rfl⟩ := quotientMap_surjective v
  rw [quotientMap_frameAction]
  change quotientMap (frameRepresentation 1 f) = _
  rw [map_one]
  rfl

theorem frameAction_mul (B C : U FrameIndex) (v : Reduced) :
    frameAction (B * C) v = frameAction B (frameAction C v) := by
  obtain ⟨f, rfl⟩ := quotientMap_surjective v
  simp only [quotientMap_frameAction]
  change quotientMap (frameRepresentation (B * C) f) =
    quotientMap (frameRepresentation B (frameRepresentation C f))
  rw [map_mul]
  rfl

def action : DeterminantComparison.Group →* (Reduced →ₗ[ℂ] Reduced) where
  toFun p := frameAction p.val.2
  map_one' := by apply LinearMap.ext; exact frameAction_one
  map_mul' p r := by apply LinearMap.ext; exact frameAction_mul p.val.2 r.val.2

/-- The comparison representation is inherited from the original section action. -/
theorem quotientMap_equivariant (p : DeterminantComparison.Group) (f : Matter) :
    quotientMap (comparisonRepresentation p f) = action p (quotientMap f) := rfl

/-- Every nonconstant original monomial survives in the actual quotient. -/
theorem quotientMap_monomial_ne_zero (i : Fin 10) (hi : i ≠ 0) :
    quotientMap (coordinates (Pi.single i (1 : ℂ))) ≠ 0 := by
  intro h
  obtain ⟨z, hz⟩ := (quotientMap_eq_zero_iff _).mp h
  have he := congrFun (congrArg coordinates.symm hz) i
  simp [constantMatter, hi] at he

/-- The three surviving blocks retain their already computed degrees. -/
abbrev Positive := (d : Fin 3) → Block d.succ

def positivePart : Matter →ₗ[ℂ] Positive where
  toFun f d := MatterDecomposition.decomposition f d.succ
  map_add' f g := by funext d; exact congrFun (map_add MatterDecomposition.decomposition f g) d.succ
  map_smul' z f := by funext d; exact congrFun (map_smul MatterDecomposition.decomposition z f) d.succ

@[simp] theorem positivePart_apply (f : Matter) (d : Fin 3) :
    positivePart f d = MatterDecomposition.decomposition f d.succ := rfl

@[simp] theorem positivePart_coordinates (c : Fin 10 → ℂ) (d : Fin 3)
    (i : BlockIndex d.succ) : positivePart (coordinates c) d i = c i.val := by
  change (coordinates.symm (coordinates c)) i.val = c i.val
  rw [LinearEquiv.symm_apply_apply]

private theorem degree_zero_iff (i : Fin 10) : degree i = 0 ↔ i = 0 := by
  fin_cases i <;> decide

@[simp] theorem positivePart_constant : positivePart constantMatter = 0 := by
  funext d i
  have hi : i.val ≠ 0 := by
    intro h
    have hd := i.property
    rw [h, (degree_zero_iff 0).mpr rfl] at hd
    exact (Fin.succ_ne_zero d) hd.symm
  change (coordinates.symm constantMatter) i.val = 0
  simp [constantMatter, hi]

theorem positivePart_kernel : LinearMap.ker positivePart = constantLine := by
  ext f
  constructor
  · intro hf
    have hzero : ∀ i : Fin 10, i ≠ 0 → (coordinates.symm f) i = 0 := by
      intro i hi
      have hd : degree i ≠ 0 := fun h => hi ((degree_zero_iff i).mp h)
      obtain ⟨d, hd⟩ := (degree i).eq_succ_of_ne_zero hd
      have he := congrFun (congrFun (show positivePart f = 0 from hf) d) ⟨i, hd⟩
      exact he
    apply Submodule.mem_span_singleton.mpr
    refine ⟨(coordinates.symm f) 0, ?_⟩
    apply coordinates.symm.injective
    simp only [map_smul, constantMatter, LinearEquiv.symm_apply_apply]
    funext i
    by_cases hi : i = 0
    · subst i; simp
    · simp [hi, hzero i hi]
  · intro hf
    obtain ⟨z, rfl⟩ := Submodule.mem_span_singleton.mp hf
    change positivePart (z • constantMatter) = 0
    rw [map_smul, positivePart_constant, smul_zero]

theorem positivePart_surjective : Function.Surjective positivePart := by
  intro v
  let allBlocks : (d : Fin 4) → Block d := Fin.cases 0 v
  refine ⟨MatterDecomposition.decomposition.symm allBlocks, ?_⟩
  funext d
  change MatterDecomposition.decomposition (MatterDecomposition.decomposition.symm allBlocks) d.succ = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- Quotient identification obtained from the computed kernel and surjectivity. -/
def decomposition : Reduced ≃ₗ[ℂ] Positive :=
  (Submodule.quotEquivOfEq constantLine (LinearMap.ker positivePart)
    positivePart_kernel.symm).trans (positivePart.quotKerEquivOfSurjective positivePart_surjective)

@[simp] theorem decomposition_quotientMap (f : Matter) :
    decomposition (quotientMap f) = positivePart f := rfl

theorem decomposition_equivariant (B : U FrameIndex) (v : Reduced) (d : Fin 3) :
    decomposition (frameAction B v) d =
      blockRepresentation d.succ B (decomposition v d) := by
  obtain ⟨f, rfl⟩ := quotientMap_surjective v
  rw [quotientMap_frameAction, decomposition_quotientMap, decomposition_quotientMap]
  exact MatterDecomposition.decomposition_equivariant B f d.succ

/-- Constants are the one removed dimension: the surviving blocks have sizes 2,3,4. -/
theorem reduced_dimension : Module.finrank ℂ Reduced = 9 := by
  rw [decomposition.finrank_eq]
  change Module.finrank ℂ ((d : Fin 3) → Block d.succ) = 9
  rw [Module.finrank_pi_fintype]
  simp only [block_dimensions]
  decide


/-- Quotienting constants removes every vector fixed by the full comparison action. -/
theorem invariant_vector_zero (v : Reduced)
    (hv : ∀ p : DeterminantComparison.Group, action p v = v) : v = 0 := by
  apply decomposition.injective
  rw [map_zero]
  funext d
  let z : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.mpr (by simp)⟩
  have h := congrArg (fun w : Reduced => decomposition w d)
    (hv (DeterminantComparison.shared (scalar FrameIndex z)))
  change decomposition (frameAction (scalar FrameIndex z) v) d = decomposition v d at h
  rw [decomposition_equivariant] at h
  change blockTransport (scalar FrameIndex z) d.succ (decomposition v d) =
    decomposition v d at h
  rw [MatterWeights.scalar_blockTransport] at h
  have hn : (star (z : ℂ)) ^ d.succ.val - 1 ≠ 0 := by
    fin_cases d <;> norm_num [z, Complex.ext_iff, pow_succ, Complex.mul_re, Complex.mul_im]
  have hzero : ((star (z : ℂ)) ^ d.succ.val - 1) • decomposition v d = 0 := by
    rw [sub_smul, one_smul, h, sub_self]
  exact (smul_eq_zero.mp hzero).resolve_left hn

end Particles.MatterConstantQuotient
