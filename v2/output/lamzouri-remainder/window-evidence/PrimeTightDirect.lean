import PrimeTightLift
import PrimeTightKernel

/-!
# Exact homogeneous kernel readings and affine actions

Appending the four complex Fourier readings to a leading one produces
a point of projective four-space, including for the identity. An affine
map has a linear lift whose first column contains the translation.
-/

namespace CompactDualSpectrum.Tight

open CompactDualSpectrum.GridComparison
open CompactDualSpectrum.Direct

local instance : Fact pR.Prime := ⟨p256_field_prime⟩

/-- Append four linear coordinates after an initial zero. -/
private noncomputable def tailPart : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 5 → ℂ) where
  toFun x := Fin.cons (α := fun _ : Fin 5 => ℂ) 0 x
  map_add' x y := by funext i; cases i using Fin.cases <;> simp
  map_smul' c x := by funext i; cases i using Fin.cases <;> simp

private theorem tailPart_eq (x : Fin 4 → ℂ) : tailPart x = hom x - hom 0 := by
  funext i
  fin_cases i <;> simp [tailPart, hom] <;> rfl

private theorem hom_add (x b : Fin 4 → ℂ) : hom x + tailPart b = hom (x + b) := by
  funext i
  fin_cases i <;> simp [tailPart, hom] <;> rfl

/-- The first coordinate weights the translation on arbitrary homogeneous inputs. -/
noncomputable def affineBlock (T : Module.End ℂ (Fin 4 → ℂ)) (b : Fin 4 → ℂ) :
    Module.End ℂ (Fin 5 → ℂ) :=
  block T + (LinearMap.proj 0).smulRight (tailPart b)

theorem affineBlock_apply (T : Module.End ℂ (Fin 4 → ℂ)) (b x : Fin 4 → ℂ) :
    affineBlock T b (hom x) = hom (T x + b) := by
  change block T (hom x) + (1 : ℂ) • tailPart b = _
  rw [block_apply, one_smul, hom_add]

theorem affine_to_block {A : Type*} (v : A → Fin 4 → ℂ) (f : A → A)
    (T : Module.End ℂ (Fin 4 → ℂ)) (b : Fin 4 → ℂ)
    (h : ∀ P, T (v P) + b = v (f P)) :
    ∃ S : Module.End ℂ (Fin 5 → ℂ), ∀ P, S (hom (v P)) = hom (v (f P)) :=
  ⟨affineBlock T b, fun P => by rw [affineBlock_apply, h]⟩

/-- Executable Gaussian-rational coefficients including the normalization entry. -/
def homPairs (p : Direct.Input) : Fin 5 → ℚ × ℚ :=
  Fin.cons (α := fun _ : Fin 5 => ℚ × ℚ) (1, 0) (kernelPairs p)

theorem hom_exact (P : P256.E.Point) (j : Fin 5) :
    hom (kernelVector P) j = ((homPairs (raw P) j).1 : ℂ) +
      ((homPairs (raw P) j).2 : ℂ) * Complex.I := by
  fin_cases j
  · simp [homPairs, hom]
  · exact kernel_exact P 0
  · exact kernel_exact P 1
  · exact kernel_exact P 2
  · exact kernel_exact P 3

theorem point_kernel_injective : Function.Injective (point ∘ kernelVector) :=
  point_comp_injective kernelVector kernel_injective

/-- The image of the origin supplies a fifth independent direction.
Differences from it span the subspace whose leading coordinate vanishes. -/
theorem hom_kernel_spans : Submodule.span ℂ (Set.range (hom ∘ kernelVector)) = ⊤ := by
  let W := Submodule.span ℂ (Set.range (hom ∘ kernelVector))
  have hv (P : P256.E.Point) : hom (kernelVector P) ∈ W :=
    Submodule.subset_span ⟨P, rfl⟩
  have h0 : hom 0 ∈ W := by simpa only [kernel_zero] using hv 0
  have htail : ⊤ ≤ W.comap tailPart := by
    rw [← kernel_spans]
    apply Submodule.span_le.mpr
    rintro _ ⟨P, rfl⟩
    change tailPart (kernelVector P) ∈ W
    rw [tailPart_eq]
    exact W.sub_mem (hv P) h0
  apply top_unique
  intro y _
  have he : y = y 0 • hom 0 + tailPart (Fin.tail y) := by
    funext i
    fin_cases i <;> simp [tailPart, hom, Fin.tail] <;> rfl
  rw [he]
  exact W.add_mem (W.smul_mem _ h0) (htail (show Fin.tail y ∈ (⊤ : Submodule ℂ (Fin 4 → ℂ)) from Submodule.mem_top))

#eval List.ofFn (homPairs none)
#eval List.ofFn (homPairs (some (8, Examples.ordinate)))

#print axioms affineBlock_apply
#print axioms affine_to_block
#print axioms hom_exact
#print axioms point_kernel_injective
#print axioms hom_kernel_spans

end CompactDualSpectrum.Tight
