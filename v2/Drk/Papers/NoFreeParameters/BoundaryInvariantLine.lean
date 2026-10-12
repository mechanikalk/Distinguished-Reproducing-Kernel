import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
The real invariant-line obstruction for a boundary readout at fixed data.

Only the underlying real vector space and its specified family of linear
symmetries enter the statement. An invariant line is preserved as a subspace;
its vectors need not be fixed. No group law, topology, scalar-algebra
identification, or irreducibility theorem for a concrete model is assumed.
Irreducibility, when used, is the explicit bottom-or-top submodule condition.
-/

noncomputable section

namespace Drk.FPL.BoundaryInvariantLine

open Module

variable {G V W : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]

/-- Preservation of a real subspace by every specified symmetry. -/
-- Review role: SUPPORT | BoundaryInvariantLine.Invariant
def Invariant (rho : G → V ≃ₗ[ℝ] V) (L : Submodule ℝ V) : Prop :=
  ∀ g x, x ∈ L → rho g x ∈ L

/-- A nonzero, one-dimensional real subspace preserved by the symmetry family. -/
-- Review role: SUPPORT | BoundaryInvariantLine.HasInvariantLine
def HasInvariantLine (rho : G → V ≃ₗ[ℝ] V) : Prop :=
  ∃ L : Submodule ℝ V, finrank ℝ L = 1 ∧ Invariant rho L

/-- The precise irreducibility premise used below; no model-specific claim. -/
-- Review role: SUPPORT | BoundaryInvariantLine.Irreducible
def Irreducible (rho : G → V ≃ₗ[ℝ] V) : Prop :=
  ∀ L : Submodule ℝ V, Invariant rho L → L = ⊥ ∨ L = ⊤

variable {rho : G → V ≃ₗ[ℝ] V}

/-- To preserve a generated line it suffices to preserve its generator's span. -/
-- Review role: BRIDGE | BoundaryInvariantLine.invariant_span_singleton_iff
theorem invariant_span_singleton_iff (v : V) :
    Invariant rho (Submodule.span ℝ {v}) ↔
      ∀ g, rho g v ∈ Submodule.span ℝ {v} := by
  constructor
  · intro h g
    exact h g v (Submodule.mem_span_singleton_self v)
  · intro h g x hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    simpa only [map_smul] using (Submodule.span ℝ {v}).smul_mem a (h g)

/-- A rank-one submodule can equivalently be supplied by a nonzero generator. -/
-- Review role: BRIDGE | BoundaryInvariantLine.hasInvariantLine_iff
theorem hasInvariantLine_iff : HasInvariantLine rho ↔
    ∃ v : V, v ≠ 0 ∧ ∀ g, rho g v ∈ Submodule.span ℝ {v} := by
  constructor
  · rintro ⟨L, hdim, hinv⟩
    letI : Nontrivial L := Module.nontrivial_of_finrank_eq_succ hdim
    obtain ⟨v, hv⟩ := exists_ne (0 : L)
    have hv' : (v : V) ≠ 0 := by
      intro h
      apply hv
      exact Subtype.ext h
    refine ⟨v, hv', fun g ↦ ?_⟩
    obtain ⟨a, ha⟩ := exists_smul_eq_of_finrank_eq_one hdim hv
      (⟨rho g v, hinv g v v.property⟩ : L)
    exact Submodule.mem_span_singleton.mpr ⟨a, congrArg Subtype.val ha⟩
  · rintro ⟨v, hv, hinv⟩
    exact ⟨Submodule.span ℝ {v}, finrank_span_singleton hv,
      (invariant_span_singleton_iff v).mpr hinv⟩

/-- An irreducible real representation of dimension greater than one has no
invariant real line. The dimension inequality is essential. -/
-- Review role: BRIDGE | BoundaryInvariantLine.not_hasInvariantLine_of_irreducible
theorem not_hasInvariantLine_of_irreducible
    (hirr : Irreducible rho) (hdim : 1 < finrank ℝ V) :
    ¬ HasInvariantLine rho := by
  rintro ⟨L, hline, hinv⟩
  rcases hirr L hinv with hbot | htop
  · rw [hbot, finrank_bot] at hline
    exact Nat.zero_ne_one hline
  · rw [htop, finrank_top] at hline
    exact (ne_of_gt hdim) hline

/-- Apply the obstruction to the actual readout line supplied at fixed data. -/
-- Review role: BRIDGE | BoundaryInvariantLine.invariant_line_obstruction
theorem invariant_line_obstruction
    (hirr : Irreducible rho) (hdim : 1 < finrank ℝ V)
    (L : Submodule ℝ V) (hrank : finrank ℝ L = 1)
    (hinv : Invariant rho L) : False :=
  not_hasInvariantLine_of_irreducible hirr hdim ⟨L, hrank, hinv⟩

/-- The zero space has no real line, independently of its symmetry family. -/
-- Review role: SUPPORT | BoundaryInvariantLine.not_hasInvariantLine_of_subsingleton
theorem not_hasInvariantLine_of_subsingleton [Subsingleton V] :
    ¬ HasInvariantLine rho := by
  rintro ⟨L, hline, _⟩
  have hzero : finrank ℝ L = 0 := Module.finrank_zero_of_subsingleton
  exact Nat.zero_ne_one (hzero.symm.trans hline)

/-- Finite dimensionality is explicit here: finrank zero alone would also
include infinite-dimensional vector spaces. -/
-- Review role: SUPPORT | BoundaryInvariantLine.not_hasInvariantLine_of_finrank_zero
theorem not_hasInvariantLine_of_finrank_zero [FiniteDimensional ℝ V]
    (hdim : finrank ℝ V = 0) : ¬ HasInvariantLine rho := by
  rintro ⟨L, hline, _⟩
  have hle := Submodule.finrank_le L
  rw [hline, hdim] at hle
  exact Nat.not_succ_le_zero 0 hle

/-- Transport a fixed invariant readout subspace along an intertwining real
linear equivalence; this is a change of presentation of the same fixed data. -/
-- Review role: BRIDGE | BoundaryInvariantLine.invariant_map
theorem invariant_map {sigma : G → W ≃ₗ[ℝ] W} (e : V ≃ₗ[ℝ] W)
    (he : ∀ g x, sigma g (e x) = e (rho g x))
    {L : Submodule ℝ V} (hinv : Invariant rho L) :
    Invariant sigma (L.map e.toLinearMap) := by
  intro g y hy
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
  change sigma g (e x) ∈ L.map e.toLinearMap
  rw [he]
  exact Submodule.mem_map.mpr ⟨rho g x, hinv g x hx, rfl⟩

/-- The rank-one condition is preserved by a real linear change of presentation. -/
-- Review role: BRIDGE | BoundaryInvariantLine.hasInvariantLine_transport
theorem hasInvariantLine_transport {sigma : G → W ≃ₗ[ℝ] W}
    (e : V ≃ₗ[ℝ] W) (he : ∀ g x, sigma g (e x) = e (rho g x))
    (hline : HasInvariantLine rho) : HasInvariantLine sigma := by
  obtain ⟨L, hdim, hinv⟩ := hline
  refine ⟨L.map e.toLinearMap, ?_, invariant_map e he hinv⟩
  exact (e.finrank_map_eq L).trans hdim

/-- A generated line transports with its generator under an intertwiner. -/
-- Review role: BRIDGE | BoundaryInvariantLine.invariant_span_transport
theorem invariant_span_transport {sigma : G → W ≃ₗ[ℝ] W}
    (e : V ≃ₗ[ℝ] W) (he : ∀ g x, sigma g (e x) = e (rho g x))
    (v : V) (hinv : Invariant rho (Submodule.span ℝ {v})) :
    Invariant sigma (Submodule.span ℝ {e v}) := by
  apply (invariant_span_singleton_iff (e v)).mpr
  intro g
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp
    ((invariant_span_singleton_iff v).mp hinv g)
  exact Submodule.mem_span_singleton.mpr ⟨a, by rw [he, ← ha, map_smul]⟩

end Drk.FPL.BoundaryInvariantLine
