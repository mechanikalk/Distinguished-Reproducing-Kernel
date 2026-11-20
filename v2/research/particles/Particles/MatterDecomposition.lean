import Particles.MatterRepresentation

/-! Exact homogeneous decomposition of the existing compact mode content.
The blocks are extracted from the derived ten monomials, not supplied as a
particle table. All actions are restrictions of the existing pullback. -/
noncomputable section
set_option autoImplicit false
namespace Particles.MatterDecomposition
open Particles.UnitaryTools Particles.MatterRepresentation
open Drk.FPL.CompactCubicSections
open Matrix

abbrev Coeff := Fin 10 → ℂ

def degree (i : Fin 10) : Fin 4 :=
  ⟨firstDegree i + secondDegree i, by fin_cases i <;> decide⟩

abbrev BlockIndex (d : Fin 4) := {i : Fin 10 // degree i = d}
abbrev Block (d : Fin 4) := BlockIndex d → ℂ

/-- Regroup the already derived coordinates by their actual total degree. -/
def split : Coeff ≃ₗ[ℂ] ((d : Fin 4) → Block d) where
  toFun c d i := c i.val
  invFun c i := c (degree i) ⟨i, rfl⟩
  left_inv _ := rfl
  right_inv c := by
    funext d i
    rcases i with ⟨i, hi⟩
    subst d
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def includeBlock (d : Fin 4) : Block d →ₗ[ℂ] Coeff where
  toFun c i := if h : degree i = d then c ⟨i, h⟩ else 0
  map_add' _ _ := by ext i; dsimp; split <;> simp
  map_smul' _ _ := by ext i; dsimp; split <;> simp

@[simp] theorem split_include_same (d : Fin 4) (c : Block d) :
    split (includeBlock d c) d = c := by
  funext i
  simp [split, includeBlock, i.property]

theorem includeBlock_injective (d : Fin 4) : Function.Injective (includeBlock d) := by
  intro c e h
  simpa using congrArg (fun v => split v d) h

def Supported (d : Fin 4) (c : Coeff) : Prop := ∀ i, degree i ≠ d → c i = 0

theorem include_supported (d : Fin 4) (c : Block d) : Supported d (includeBlock d c) := by
  intro i hi
  simp [includeBlock, hi]

theorem include_split_of_supported (d : Fin 4) (c : Coeff) (hc : Supported d c) :
    includeBlock d (split c d) = c := by
  funext i
  by_cases h : degree i = d
  · simp [includeBlock, split, h]
  · simp [includeBlock, h, hc i h]

/-- A criterion proved on actual section functions, using injective synthesis. -/
theorem synthesis_scale (c : Coeff) (t : ℂ) (z : Vec) :
    synthesis c (t • z) = synthesis (fun i => t ^ (degree i).val * c i) z := by
  simp only [synthesis_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [monomial, Pi.smul_apply, smul_eq_mul, mul_pow, degree, pow_add]
  ring

theorem supported_iff_homogeneous (d : Fin 4) (c : Coeff) : Supported d c ↔
    ∀ (t : ℂ) (z : Vec), synthesis c (t • z) = t ^ d.val * synthesis c z := by
  constructor
  · intro hc t z
    rw [synthesis_scale, synthesis_apply, synthesis_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : degree i = d
    · rw [hi]; ring
    · rw [hc i hi]; ring
  · intro h
    have he : (fun i => (2 : ℂ) ^ (degree i).val * c i) =
        (fun i => (2 : ℂ) ^ d.val * c i) := by
      apply synthesis_injective
      funext z
      rw [← synthesis_scale, h]
      simp [synthesis_apply, Finset.mul_sum, mul_assoc]
    intro i hi
    have hv := congrFun he i
    have hn : (2 : ℂ) ^ (degree i).val ≠ 2 ^ d.val := by
      fin_cases i <;> fin_cases d <;> norm_num [degree, firstDegree, secondDegree] at *
    exact (mul_eq_mul_right_iff.mp hv).resolve_left hn

def coeffTransport (B : U FrameIndex) : Coeff ≃ₗ[ℂ] Coeff :=
  coordinates.trans ((transport B).trans coordinates.symm)

@[simp] theorem synthesis_transport (B : U FrameIndex) (c : Coeff) (z : Vec) :
    synthesis (coeffTransport B c) z = synthesis c (B.val.conjTranspose.mulVec z) := by
  have h := congrArg (fun f : Matter => (f : Drk.FPL.GlobalReturnSuccessor.Section) z)
    (coordinates.apply_symm_apply (transport B (coordinates c)))
  exact h

theorem coeffTransport_one (c : Coeff) : coeffTransport 1 c = c := by
  change coordinates.symm (frameRepresentation 1 (coordinates c)) = c
  rw [map_one]
  exact coordinates.symm_apply_apply c

theorem coeffTransport_mul (B C : U FrameIndex) (c : Coeff) :
    coeffTransport (B*C) c = coeffTransport B (coeffTransport C c) := by
  apply coordinates.injective
  simp only [coeffTransport, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  exact congrArg (fun e : Matter ≃ₗ[ℂ] Matter => e (coordinates c))
    (frameRepresentation.map_mul B C)

theorem transport_supported (B : U FrameIndex) (d : Fin 4) (c : Coeff)
    (hc : Supported d c) : Supported d (coeffTransport B c) := by
  rw [supported_iff_homogeneous] at hc ⊢
  intro t z
  rw [synthesis_transport, synthesis_transport, Matrix.mulVec_smul, hc]

def blockTransport (B : U FrameIndex) (d : Fin 4) : Block d →ₗ[ℂ] Block d where
  toFun c := split (coeffTransport B (includeBlock d c)) d
  map_add' c e := by simp [map_add]
  map_smul' a c := by simp

theorem include_blockTransport (B : U FrameIndex) (d : Fin 4) (c : Block d) :
    includeBlock d (blockTransport B d c) = coeffTransport B (includeBlock d c) :=
  include_split_of_supported d _ (transport_supported B d _ (include_supported d c))

@[simp] theorem blockTransport_one (d : Fin 4) (c : Block d) : blockTransport 1 d c = c := by
  change split (coeffTransport 1 (includeBlock d c)) d = c
  rw [coeffTransport_one, split_include_same]

theorem blockTransport_mul (B C : U FrameIndex) (d : Fin 4) (c : Block d) :
    blockTransport (B*C) d c = blockTransport B d (blockTransport C d c) := by
  apply includeBlock_injective d
  rw [include_blockTransport, include_blockTransport, include_blockTransport, coeffTransport_mul]

/-- The degree sectors are honest representations, obtained by restriction. -/
def blockRepresentation (d : Fin 4) : U FrameIndex →* (Block d →ₗ[ℂ] Block d) where
  toFun B := blockTransport B d
  map_one' := by apply LinearMap.ext; intro c; exact blockTransport_one d c
  map_mul' B C := by apply LinearMap.ext; intro c; exact blockTransport_mul B C d c

theorem reconstruct_blocks (c : Coeff) :
    (∑ d : Fin 4, includeBlock d (split c d)) = c := by
  funext i
  simp [includeBlock, split, Finset.sum_apply]

/-- All four blocks exhaust the actual content, with no discarded coordinates. -/
def decomposition : Matter ≃ₗ[ℂ] ((d : Fin 4) → Block d) := coordinates.symm.trans split

theorem split_transport (B : U FrameIndex) (c : Coeff) (d : Fin 4) :
    split (coeffTransport B c) d = blockTransport B d (split c d) := by
  conv_lhs => rw [← reconstruct_blocks c]
  simp only [map_sum]
  have hs (e : Fin 4) :
      split (coeffTransport B (includeBlock e (split c e))) d =
        if e = d then blockTransport B d (split c d) else 0 := by
    by_cases h : e = d
    · subst e; simp [blockTransport]
    · rw [← include_blockTransport]
      funext i
      have hi : degree i.val ≠ e := by rw [i.property]; exact Ne.symm h
      simp [split, includeBlock, hi, h]
  simp only [Finset.sum_apply, hs]
  simp

theorem decomposition_equivariant (B : U FrameIndex) (f : Matter) (d : Fin 4) :
    decomposition (transport B f) d = blockRepresentation d B (decomposition f d) := by
  have h := split_transport B (coordinates.symm f) d
  simpa [decomposition, coeffTransport] using h

theorem block_dimensions (d : Fin 4) : Module.finrank ℂ (Block d) = d.val + 1 := by
  rw [Module.finrank_fintype_fun_eq_card]
  fin_cases d <;> decide

theorem distinct_block_dimensions (d e : Fin 4) (h : d ≠ e) :
    Module.finrank ℂ (Block d) ≠ Module.finrank ℂ (Block e) := by
  rw [block_dimensions, block_dimensions]
  intro he
  exact h (Fin.ext (by omega))

/-- Indexed mode content repeats this derived decomposition once per retained index. -/
def indexedDecomposition (Index : Type*) : Contents Index ≃ₗ[ℂ] (Index → (d : Fin 4) → Block d) :=
  LinearEquiv.piCongrRight (fun _ => decomposition)

theorem indexed_dimension (Index : Type*) [Fintype Index] :
    Module.finrank ℂ (Contents Index) = Fintype.card Index * 10 := by
  haveI : FiniteDimensional ℂ Matter := coordinates.finiteDimensional
  simp [Contents, Module.finrank_pi_fintype, matter_finrank]

end Particles.MatterDecomposition
