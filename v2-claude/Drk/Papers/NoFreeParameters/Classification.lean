import Drk.Papers.NoFreeParameters.GeneratedResponse

/-!
Closing the geometry: from C6 to constant curvature to the ball.

The April 2026 versions of the Fixed Point Law obtain the ball from three
facts about the kernel-induced metric `g_K = i∂∂̄ log K(z,z)`: constant
holomorphic sectional curvature, completeness, and simple connectedness
(v4 §12, Zenodo 19779033). Constant curvature there came from the assumed
kernel form. Here it is derived from the paper's C6 in its full reading,
"no angular invariants": the isotropy of the seed acts transitively on
unit directions (`TwoPointHomogeneous`, Wang 1952). Then:

- `invariant_const_of_twoPoint`: every isotropy-invariant function of
  direction is constant. Holomorphic sectional curvature at the seed is such
  a function (isometries preserve curvature), so it is constant at the seed.
- `transitive_of_phases` (homogeneity from generated admission) spreads the
  constant to every admitted point: `constant_curvature_of_closure`.
- Contrapositive: `not_twoPoint_of_nonconstant_curvature`. Non-constant
  curvature is a nonzero angular invariant, contradicting scalar-only
  obstruction.
- The same clause gives `irreducible_of_twoPoint`, hence the scalar return by
  Schur, hence the generated C7 line. One clause drives both halves.

Nothing is cited. Curvature is a functional of the kernel
(`CurvatureData.ofKernel`), so its equivariance under kernel-preserving
equivalences is a theorem. The endpoint `IsComplexHyperbolicPlane` is the
definition of `CH²` (homogeneous, constant negative holomorphic sectional
curvature, complex dimension two, complete, simply connected); the
uniqueness of that model up to isometry (Hawley 1953, Igusa 1954) is never
used. The dimension comes from `GeneratedResponse.selection_of_jet`, which
needs no ball: the jet-horizontal subspace of any kernel has codimension one
where the first-order response is nonzero. Completeness, simple
connectedness and the negative sign (noncompactness, from the boundary
response) are the datum's, with v4 §12's justifications.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.Classification

open Drk.DRK Drk.DRK.RecursiveResponse Drk.FPL.GeneratedResponse

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

section Homogeneity

/-- The presentation equivalences act transitively on an admitted domain from
the seed: every admitted state is the image of the seed under an equivalence. -/
def Transitive (S : Set (H ≃ₗᵢ[ℂ] H)) (admitted : H → Prop) (u : H) : Prop :=
  ∀ s, admitted s → ∃ g ∈ S, g u = s

/-- Homogeneity, proved: if the equivalences contain the phases, they act
transitively on the closure-generated domain. -/
theorem transitive_of_phases {S : Set (H ≃ₗᵢ[ℂ] H)}
    (phase : ∀ c : ℂ, ‖c‖ = 1 → H ≃ₗᵢ[ℂ] H)
    (hphase : ∀ c hc, ∀ v, phase c hc v = c • v)
    (hS : ∀ c hc, phase c hc ∈ S) (u : H) :
    Transitive S (fun s => s ∈ phaseOrbit u) u := by
  rintro s ⟨c, hc, rfl⟩
  exact ⟨phase c hc, hS c hc, hphase c hc u⟩

end Homogeneity

section TwoPoint

/-- The isotropy of the seed: equivalences fixing it. -/
def Isotropy (S : Set (H ≃ₗᵢ[ℂ] H)) (u : H) : Set (H ≃ₗᵢ[ℂ] H) :=
  {g | g ∈ S ∧ g u = u}

/-- C6 in full: no angular invariants. The isotropy acts transitively on unit
directions at the seed (two-point homogeneity, Wang 1952). For a compact
isotropy group this is equivalent to "every invariant function of direction
is constant", which is the paper's "No angular invariants" lemma. -/
def TwoPointHomogeneous (S : Set (H ≃ₗᵢ[ℂ] H)) (u : H) : Prop :=
  ∀ v w : H, ‖v‖ = 1 → ‖w‖ = 1 → ∃ g ∈ Isotropy S u, g v = w

/-- No angular invariants: an isotropy-invariant function of direction is
constant on unit directions. -/
theorem invariant_const_of_twoPoint {S : Set (H ≃ₗᵢ[ℂ] H)} {u : H}
    (h2 : TwoPointHomogeneous S u) {α : Type*} (f : H → α)
    (hinv : ∀ g ∈ Isotropy S u, ∀ v, f (g v) = f v)
    {v w : H} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) : f v = f w := by
  obtain ⟨g, hg, hgv⟩ := h2 v w hv hw
  rw [← hgv, hinv g hg]

/-- The contrapositive: a nonconstant invariant function of direction is an
angular invariant, and refutes C6. -/
theorem not_twoPoint_of_nonconstant {S : Set (H ≃ₗᵢ[ℂ] H)} {u : H}
    {α : Type*} (f : H → α)
    (hinv : ∀ g ∈ Isotropy S u, ∀ v, f (g v) = f v)
    {v w : H} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hne : f v ≠ f w) :
    ¬ TwoPointHomogeneous S u :=
  fun h2 => hne (invariant_const_of_twoPoint h2 f hinv hv hw)

/-- The isotropy as linear maps, for Schur. -/
def isotropyMaps (S : Set (H ≃ₗᵢ[ℂ] H)) (u : H) : Set (H →ₗ[ℂ] H) :=
  {f | ∃ g ∈ Isotropy S u, f = g.toLinearEquiv.toLinearMap}

/-- Two-point homogeneity gives irreducibility of the isotropy on the whole
space: an invariant subspace containing one unit vector contains them all. -/
theorem irreducible_of_twoPoint {S : Set (H ≃ₗᵢ[ℂ] H)} {u : H}
    (h2 : TwoPointHomogeneous S u) : Covariance.Irreducible (isotropyMaps S u) := by
  intro W hW
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    obtain ⟨w, hwW, hw0⟩ := (Submodule.ne_bot_iff W).mp hbot
    have hnorm : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
    set w₁ : H := (‖w‖⁻¹ : ℂ) • w with hw₁
    have hw₁W : w₁ ∈ W := W.smul_mem _ hwW
    have hw₁ : ‖w₁‖ = 1 := by
      simp [hw₁, norm_smul, hnorm]
    apply eq_top_iff.mpr
    intro v _
    by_cases hv0 : v = 0
    · rw [hv0]; exact W.zero_mem
    · have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
      have hvC : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast hvn
      have hv₁ : ‖(‖v‖ : ℂ)⁻¹ • v‖ = 1 := by simp [norm_smul, hvn]
      obtain ⟨g, hg, hgv⟩ := h2 w₁ ((‖v‖ : ℂ)⁻¹ • v) hw₁ hv₁
      have hmem : (‖v‖ : ℂ)⁻¹ • v ∈ W := by
        rw [← hgv]
        exact hW _ ⟨g, hg, rfl⟩ w₁ hw₁W
      have hsm := W.smul_mem (‖v‖ : ℂ) hmem
      rwa [smul_smul, mul_inv_cancel₀ hvC, one_smul] at hsm

end TwoPoint

section Curvature

/-- Holomorphic sectional curvature as data: a function of a point and a
direction, equivariant under the equivalences. The equivariance field is
the geometric fact that isometries of `g_K` preserve holomorphic sectional
curvature; the equivalences preserve `K`, hence `log K(z,z)`, hence `g_K`. -/
structure CurvatureData (S : Set (H ≃ₗᵢ[ℂ] H)) where
  curv : H → H → ℝ
  equivariant : ∀ g ∈ S, ∀ x v, curv (g x) (g v) = curv x v

/-- Curvature as a functional of the kernel: any recipe `Ψ` applied to the
kernel restricted to the complex line through `x` in direction `v`. Under
kernel-preserving equivalences its equivariance is a THEOREM, so no
"isometries preserve curvature" field is needed. -/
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

/-- Constant holomorphic sectional curvature on the admitted domain. -/
def ConstantCurvature (S : Set (H ≃ₗᵢ[ℂ] H)) (C : CurvatureData S)
    (admitted : H → Prop) (κ : ℝ) : Prop :=
  ∀ x, admitted x → ∀ v, ‖v‖ = 1 → C.curv x v = κ

/-- Curvature at the seed is an isotropy-invariant function of direction. -/
theorem curv_isotropy_invariant {S : Set (H ≃ₗᵢ[ℂ] H)} (C : CurvatureData S) (u : H) :
    ∀ g ∈ Isotropy S u, ∀ v, C.curv u (g v) = C.curv u v := by
  intro g hg v
  have := C.equivariant g hg.1 u v
  rwa [hg.2] at this

/-- Constant curvature, derived: C6 (no angular invariants) makes curvature
constant at the seed; homogeneity spreads it to the admitted domain. -/
theorem constant_curvature_of_closure {S : Set (H ≃ₗᵢ[ℂ] H)} (C : CurvatureData S)
    {u : H} (hu : u ≠ 0) (h2 : TwoPointHomogeneous S u)
    {admitted : H → Prop} (htrans : Transitive S admitted u) :
    ∃ κ, ConstantCurvature S C admitted κ := by
  set u₁ : H := (‖u‖⁻¹ : ℂ) • u with hu₁
  have hu₁ : ‖u₁‖ = 1 := by
    simp [hu₁, norm_smul, norm_ne_zero_iff.mpr hu]
  refine ⟨C.curv u u₁, ?_⟩
  intro x hx v hv
  obtain ⟨g, hg, rfl⟩ := htrans x hx
  have hv' : ‖g.symm v‖ = 1 := by rw [g.symm.norm_map, hv]
  have hgv : g (g.symm v) = v := g.apply_symm_apply v
  rw [← hgv, C.equivariant g hg]
  exact invariant_const_of_twoPoint h2 (C.curv u) (curv_isotropy_invariant C u) hv' hu₁

/-- The contrapositive: nonconstant curvature at the seed refutes C6. -/
theorem not_twoPoint_of_nonconstant_curvature {S : Set (H ≃ₗᵢ[ℂ] H)}
    (C : CurvatureData S) (u : H) {v w : H} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hne : C.curv u v ≠ C.curv u w) : ¬ TwoPointHomogeneous S u :=
  not_twoPoint_of_nonconstant (C.curv u) (curv_isotropy_invariant C u) hv hw hne

end Curvature

section Characterization

/-- What "is `CH²`" means: homogeneous, constant negative holomorphic
sectional curvature, complex dimension two, together with the datum's
completeness and simple connectedness. This is the definition of the
complex hyperbolic plane. Hawley 1953 and Igusa 1954 show the model is
unique up to isometry; that uniqueness is NOT used anywhere here. -/
structure IsComplexHyperbolicPlane (S : Set (H ≃ₗᵢ[ℂ] H)) (C : CurvatureData S)
    (admitted : H → Prop) (Complete SimplyConnected : Prop) : Prop where
  homogeneous : ∃ u, Transitive S admitted u
  curvature : ∃ κ, κ < 0 ∧ ConstantCurvature S C admitted κ
  dimension : Module.finrank ℂ H = 2
  complete : Complete
  simplyConnected : SimplyConnected

/-- The closure is the complex hyperbolic plane. Inputs: C6 in full (no
angular invariants at the seed), homogeneity (proved from generated
admission when the equivalences contain the phases), curvature computed
from the kernel (equivariance derived), the datum's sign, completeness and
simple connectedness, and the jet-horizontal identification of the
closure-generated response (C7 proved) with a nonzero first-order
response (C5). Nothing is cited. -/
theorem complexHyperbolicPlane_of_closure {X : Type*} [FiniteDimensional ℂ H]
    [CompleteSpace H] [RKHS ℂ H X ℂ]
    {S : Set (H ≃ₗᵢ[ℂ] H)} (C : CurvatureData S)
    (P : ClosureProposal (X → X → ℂ) H) (T : H →L[ℂ] H) {l : ℂ} (hl : ‖l‖ = 1)
    (u : H) (hu : u ≠ 0) (hT : ∀ x, T x = l • x)
    (hact : ∀ x, P.action x = some (P.kernel, T x))
    (hcarry : ∀ s : H, s ≠ 0 → P.properlyCarries P.kernel s)
    (h2 : TwoPointHomogeneous S u)
    (htrans : Transitive S (generatedDomain P T hl u hu hT hact hcarry).admitted u)
    (hneg : ∀ κ, ConstantCurvature S C
      (generatedDomain P T hl u hu hT hact hcarry).admitted κ → κ < 0)
    {Complete SimplyConnected : Prop} (hC : Complete) (hS : SimplyConnected)
    {r : H →L[ℂ] ℂ} (hr : r ≠ 0) (hmem : u ∈ ChartDimension.jetHorizontal r)
    (hgen : generatedResponse P T hl u hu hT hact hcarry = ChartDimension.jetHorizontal r) :
    IsComplexHyperbolicPlane S C (generatedDomain P T hl u hu hT hact hcarry).admitted
      Complete SimplyConnected := by
  obtain ⟨κ, hκ⟩ := constant_curvature_of_closure C hu h2 htrans
  exact ⟨⟨u, htrans⟩, ⟨κ, hneg κ hκ, hκ⟩,
    (selection_of_jet P T hl u hu hT hact hcarry hr hmem).mp hgen, hC, hS⟩

end Characterization
end Drk.FPL.Classification
