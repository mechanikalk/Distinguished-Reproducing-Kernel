import Drk.Papers.NoFreeParameters.GeneratedResponse

/-!
Dimension two from single-channel absorption, with the objects typed correctly.

Corrected after the September 23 review. The earlier version put the
basepoint and the response directions in one place and asked the isotropy
of a nonzero vector to be transitive on all unit vectors, which is
impossible; it also equated the phase line through a state with the
horizontal subspace at another point. Both are gone.

Objects, now separated:

- a basepoint `p : H` and the kernel's first-order response `r` there;
- the horizontal subspace `W = jetHorizontal r` (codimension one when
  `r ≠ 0`, C5);
- the isotropy of `p` among the presentation equivalences, acting on `W`
  (it preserves `W` because it preserves `r`);
- C6 in full, on `W` only: the isotropy is transitive on unit vectors of
  `W` (`TwoPointHomogeneousOn`). Satisfiable: `U(n−1)` on `ℂ^{n−1}`;
  `FixedPointLawChecks` exhibits it on `ℂ²`.
- C7, single-channel absorption, on the right object: the admitted
  horizontal response at `p` is one nonzero complex line
  (`hC7 : A = span {u}`, `A ≤ W`). This is an INPUT of the datum. It is not
  derivable from the other clauses: the ball in `ℂ³` satisfies every other
  clause with a two-dimensional admitted horizontal response, which is why
  the paper needs C7 to select `n = 2`.
- Naturality of admission: the isotropy maps admitted horizontal responses
  to admitted horizontal responses.

Then `horizontal_eq_line_of_single_channel`: the admitted line is all of
`W`, so `dim W = 1`, so `dim H = 2` (`dimension_two_of_single_channel`).
No identification hypothesis between unrelated objects remains.

The curvature statements are reduced to what they are: any functional of
the kernel restricted to a complex line is invariant under kernel-preserving
equivalences (`CurvatureData.ofKernel`), hence constant on horizontal unit
directions under C6 (`kernel_line_functional_const`). Whether such a
functional is holomorphic sectional curvature is not addressed; mathlib has
no curvature, and no predicate here should be read as "is `CH²`".
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.Classification

open Drk.DRK Drk.FPL.GeneratedResponse Drk.FPL.ChartDimension

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

section Isotropy

/-- The isotropy of a basepoint among the presentation equivalences. -/
def Isotropy (S : Set (H ≃ₗᵢ[ℂ] H)) (p : H) : Set (H ≃ₗᵢ[ℂ] H) :=
  {g | g ∈ S ∧ g p = p}

/-- C6 in full, on a subspace `W` of directions at `p`: the isotropy of `p`
acts transitively on unit vectors of `W`. -/
def TwoPointHomogeneousOn (S : Set (H ≃ₗᵢ[ℂ] H)) (p : H) (W : Submodule ℂ H) : Prop :=
  ∀ v ∈ W, ∀ w ∈ W, ‖v‖ = 1 → ‖w‖ = 1 → ∃ g ∈ Isotropy S p, g v = w

/-- Naturality of admission: the isotropy of `p` maps admitted responses at
`p` to admitted responses at `p`. -/
def Natural (S : Set (H ≃ₗᵢ[ℂ] H)) (p : H) (A : Submodule ℂ H) : Prop :=
  ∀ g ∈ Isotropy S p, ∀ v ∈ A, g v ∈ A

/-- An equivalence preserving the response functional preserves the
horizontal subspace. -/
theorem jetHorizontal_natural {r : H →L[ℂ] ℂ} (g : H ≃ₗᵢ[ℂ] H)
    (hg : ∀ v, r (g v) = r v) {v : H} (hv : v ∈ jetHorizontal r) :
    g v ∈ jetHorizontal r := by
  change r (g v) = 0
  rw [hg v]
  exact hv

/-- No angular invariants: a function of direction invariant under the
isotropy is constant on unit vectors of `W`. -/
theorem invariant_const_of_twoPointOn {S : Set (H ≃ₗᵢ[ℂ] H)} {p : H}
    {W : Submodule ℂ H} (h2 : TwoPointHomogeneousOn S p W) {α : Type*} (f : H → α)
    (hinv : ∀ g ∈ Isotropy S p, ∀ v, f (g v) = f v)
    {v w : H} (hv : v ∈ W) (hw : w ∈ W) (hv1 : ‖v‖ = 1) (hw1 : ‖w‖ = 1) :
    f v = f w := by
  obtain ⟨g, hg, hgv⟩ := h2 v hv w hw hv1 hw1
  rw [← hgv, hinv g hg]

/-- The contrapositive: a nonconstant invariant function of horizontal
direction refutes C6 on `W`. -/
theorem not_twoPointOn_of_nonconstant {S : Set (H ≃ₗᵢ[ℂ] H)} {p : H}
    {W : Submodule ℂ H} {α : Type*} (f : H → α)
    (hinv : ∀ g ∈ Isotropy S p, ∀ v, f (g v) = f v)
    {v w : H} (hv : v ∈ W) (hw : w ∈ W) (hv1 : ‖v‖ = 1) (hw1 : ‖w‖ = 1)
    (hne : f v ≠ f w) : ¬ TwoPointHomogeneousOn S p W :=
  fun h2 => hne (invariant_const_of_twoPointOn h2 f hinv hv hw hv1 hw1)

end Isotropy

section SingleChannel

/-- Single-channel absorption (C7) on the horizontal response, natural under
an isotropy that is transitive on unit horizontal directions (C6), exhausts
the whole horizontal subspace. -/
theorem horizontal_eq_line_of_single_channel {S : Set (H ≃ₗᵢ[ℂ] H)} {p : H}
    {W : Submodule ℂ H} (h2 : TwoPointHomogeneousOn S p W)
    {A : Submodule ℂ H} (hnat : Natural S p A) (hAW : A ≤ W)
    {u : H} (hu : u ≠ 0) (hC7 : A = Submodule.span ℂ {u}) :
    W = Submodule.span ℂ {u} := by
  have huA : u ∈ A := by rw [hC7]; exact Submodule.mem_span_singleton_self u
  have huW : u ∈ W := hAW huA
  have hun : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  have huC : (‖u‖ : ℂ) ≠ 0 := by exact_mod_cast hun
  have hu₁W : (‖u‖ : ℂ)⁻¹ • u ∈ W := W.smul_mem _ huW
  have hu₁ : ‖(‖u‖ : ℂ)⁻¹ • u‖ = 1 := by simp [norm_smul, hun]
  apply le_antisymm
  · intro w hwW
    by_cases hw0 : w = 0
    · rw [hw0]; exact Submodule.zero_mem _
    · have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
      have hwC : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast hwn
      have hw₁W : (‖w‖ : ℂ)⁻¹ • w ∈ W := W.smul_mem _ hwW
      have hw₁ : ‖(‖w‖ : ℂ)⁻¹ • w‖ = 1 := by simp [norm_smul, hwn]
      obtain ⟨g, hg, hgv⟩ := h2 _ hu₁W _ hw₁W hu₁ hw₁
      have hmem : (‖w‖ : ℂ)⁻¹ • w ∈ A := by
        rw [← hgv]
        exact hnat g hg _ (A.smul_mem _ huA)
      have hsm := A.smul_mem (‖w‖ : ℂ) hmem
      rw [smul_smul, mul_inv_cancel₀ hwC, one_smul] at hsm
      rw [← hC7]
      exact hsm
  · exact (Submodule.span_singleton_le_iff_mem u W).mpr huW

/-- Dimension two, with every object in its place: C5 (`r ≠ 0`), C6 on the
horizontal subspace, naturality, and C7 as a single nonzero horizontal line.
The count is `jetHorizontal_finrank`; nothing is identified by hypothesis. -/
theorem dimension_two_of_single_channel [FiniteDimensional ℂ H]
    {S : Set (H ≃ₗᵢ[ℂ] H)} {p : H} {r : H →L[ℂ] ℂ} (hr : r ≠ 0)
    (h2 : TwoPointHomogeneousOn S p (jetHorizontal r))
    {A : Submodule ℂ H} (hnat : Natural S p A) (hAW : A ≤ jetHorizontal r)
    {u : H} (hu : u ≠ 0) (hC7 : A = Submodule.span ℂ {u}) :
    Module.finrank ℂ H = 2 := by
  have hW := horizontal_eq_line_of_single_channel h2 hnat hAW hu hC7
  have huW : u ∈ jetHorizontal r := hAW (by rw [hC7]; exact Submodule.mem_span_singleton_self u)
  exact (line_eq_jetHorizontal_iff hr hu huW).mp hW.symm

/-- Without C7 nothing selects the dimension: whenever the horizontal
subspace has dimension at least two, no single line exhausts it. This is
the `ℂ³` ball with its full horizontal response admitted. -/
theorem no_single_channel_of_finrank_ge_two [FiniteDimensional ℂ H]
    {W : Submodule ℂ H} (hW : 2 ≤ Module.finrank ℂ W) {u : H} (hu : u ≠ 0) :
    W ≠ Submodule.span ℂ {u} := by
  intro h
  rw [h, finrank_span_singleton hu] at hW
  omega

end SingleChannel

section Curvature

/-- Curvature-type data: a function of a point and a direction, equivariant
under the equivalences. -/
structure CurvatureData (S : Set (H ≃ₗᵢ[ℂ] H)) where
  curv : H → H → ℝ
  equivariant : ∀ g ∈ S, ∀ x v, curv (g x) (g v) = curv x v

/-- Any recipe applied to the kernel restricted to the complex line through
`x` in direction `v` is equivariant under kernel-preserving equivalences.
This is the only sense in which "isometries preserve curvature" is proved
here; whether a given recipe is holomorphic sectional curvature is not. -/
def CurvatureData.ofKernel (S : Set (H ≃ₗᵢ[ℂ] H)) (K : H → H → ℂ)
    (Ψ : (ℂ → ℂ → ℂ) → ℝ) (hK : ∀ g ∈ S, ∀ z w, K (g z) (g w) = K z w) :
    CurvatureData S where
  curv := fun x v => Ψ (fun s t => K (x + s • v) (x + t • v))
  equivariant := by
    intro g hg x v
    show Ψ (fun s t => K (g x + s • g v) (g x + t • g v)) =
      Ψ (fun s t => K (x + s • v) (x + t • v))
    congr 1
    funext s t
    rw [show g x + s • g v = g (x + s • v) by simp,
      show g x + t • g v = g (x + t • v) by simp, hK g hg]

/-- At the basepoint, such a functional is isotropy-invariant in the direction. -/
theorem curv_isotropy_invariant {S : Set (H ≃ₗᵢ[ℂ] H)} (C : CurvatureData S) (p : H) :
    ∀ g ∈ Isotropy S p, ∀ v, C.curv p (g v) = C.curv p v := by
  intro g hg v
  have := C.equivariant g hg.1 p v
  rwa [hg.2] at this

/-- Under C6 on `W`, every kernel-line functional is constant on unit
horizontal directions at the basepoint. -/
theorem kernel_line_functional_const {S : Set (H ≃ₗᵢ[ℂ] H)} (C : CurvatureData S)
    {p : H} {W : Submodule ℂ H} (h2 : TwoPointHomogeneousOn S p W)
    {v w : H} (hv : v ∈ W) (hw : w ∈ W) (hv1 : ‖v‖ = 1) (hw1 : ‖w‖ = 1) :
    C.curv p v = C.curv p w :=
  invariant_const_of_twoPointOn h2 (C.curv p) (curv_isotropy_invariant C p) hv hw hv1 hw1

end Curvature
end Drk.FPL.Classification
