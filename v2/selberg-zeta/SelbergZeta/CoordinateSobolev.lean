import SelbergZeta.HyperbolicGreen
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.L2Space

/-!
The weak first-order Sobolev space on an open coordinate domain. Elements are
L² functions together with their two distributional derivatives. The graph is
closed, and the zeroth projection is injective: derivative uniqueness is proved
using smooth test functions, rather than included as an assumption.

This is a local space. In particular, it imposes no boundary conditions and does
not identify opposite sides of a fundamental polygon.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set
open scoped InnerProductSpace ContDiff

namespace SelbergZeta

def coordinateTest (Ω : Set (ℝ × ℝ)) :=
  {φ : ℝ × ℝ → ℝ // ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω}

def coordinateTestL2 {Ω : Set (ℝ × ℝ)} (φ : coordinateTest Ω) :
    Lp ℂ 2 (volume.restrict Ω) :=
  ((Complex.continuous_ofReal.comp φ.2.1.continuous).memLp_of_hasCompactSupport
    (φ.2.2.1.comp_left Complex.ofReal_zero)).toLp (fun p ↦ (φ.1 p : ℂ))

theorem coordinateTestL2_inner {Ω : Set (ℝ × ℝ)} (φ : coordinateTest Ω)
    (u : Lp ℂ 2 (volume.restrict Ω)) :
    inner ℂ (coordinateTestL2 φ) u = ∫ p in Ω, φ.1 p • u p := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp
    ((Complex.continuous_ofReal.comp φ.2.1.continuous).memLp_of_hasCompactSupport
      (φ.2.2.1.comp_left Complex.ofReal_zero))] with p hp
  change inner ℂ ((coordinateTestL2 φ) p) (u p) = _
  change (coordinateTestL2 φ) p = (φ.1 p : ℂ) at hp
  rw [hp]
  simp [RCLike.inner_apply, Complex.real_smul, mul_comm]

/-- Smooth tests compactly supported inside an open set separate its L² space. -/
theorem coordinateTestL2_separates {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (u : Lp ℂ 2 (volume.restrict Ω))
    (hu : ∀ φ : coordinateTest Ω, inner ℂ (coordinateTestL2 φ) u = 0) : u = 0 := by
  have hm : MemLp (Ω.indicator u) 2 volume :=
    (memLp_indicator_iff_restrict hΩ.measurableSet).mpr (Lp.memLp u)
  have hz := hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((hm.locallyIntegrable (by norm_num)).locallyIntegrableOn Ω) (fun φ hφ hc hs ↦ ?_)
  · apply Lp.ext
    filter_upwards [(ae_restrict_iff' hΩ.measurableSet).mpr hz,
      ae_restrict_mem hΩ.measurableSet, Lp.coeFn_zero ℂ 2 (volume.restrict Ω)] with p hp hmem hz
    have hup : u p = 0 := by simpa [indicator_of_mem hmem] using hp
    exact hup.trans hz.symm
  · have ht := hu ⟨φ, hφ, hc, hs⟩
    rw [coordinateTestL2_inner] at ht
    rw [← integral_indicator hΩ.measurableSet] at ht
    convert ht using 1
    apply integral_congr_ae
    filter_upwards with p
    by_cases hp : p ∈ Ω <;> simp [hp]

def coordinateTestDerivativeL2 {Ω : Set (ℝ × ℝ)} (φ : coordinateTest Ω)
    (e : ℝ × ℝ) : Lp ℂ 2 (volume.restrict Ω) :=
  ((Complex.continuous_ofReal.comp
    (((φ.2.1.fderiv_right (m := 0) (by simp)).clm_apply contDiff_const).continuous)).memLp_of_hasCompactSupport
    ((φ.2.2.1.fderiv_apply ℝ e).comp_left Complex.ofReal_zero)).toLp
      (fun p ↦ ((fderiv ℝ φ.1 p e : ℝ) : ℂ))

@[reducible]
def coordinateJet (Ω : Set (ℝ × ℝ)) :=
  PiLp 2 (fun _ : Fin 3 ↦ Lp ℂ 2 (volume.restrict Ω))

def coordinateAxis (i : Fin 2) : ℝ × ℝ := if i = 0 then (1, 0) else (0, 1)

def weakDerivativeConstraint {Ω : Set (ℝ × ℝ)} (φ : coordinateTest Ω)
    (i : Fin 2) : coordinateJet Ω →L[ℂ] ℂ :=
  (innerSL ℂ (coordinateTestL2 φ)).comp (PiLp.proj 2 _ i.succ) +
    (innerSL ℂ (coordinateTestDerivativeL2 φ (coordinateAxis i))).comp (PiLp.proj 2 _ 0)

/-- The actual weak derivative graph, with no boundary conditions. -/
def coordinateSobolev (Ω : Set (ℝ × ℝ)) : Submodule ℂ (coordinateJet Ω) :=
  ⨅ (φ : coordinateTest Ω) (i : Fin 2), (weakDerivativeConstraint φ i).ker

theorem coordinateSobolev_mem_iff {Ω : Set (ℝ × ℝ)} (v : coordinateJet Ω) :
    v ∈ coordinateSobolev Ω ↔ ∀ (φ : coordinateTest Ω) (i : Fin 2),
      inner ℂ (coordinateTestL2 φ) (v i.succ) +
        inner ℂ (coordinateTestDerivativeL2 φ (coordinateAxis i)) (v 0) = 0 := by
  simp [coordinateSobolev, weakDerivativeConstraint]

theorem coordinateSobolev_isClosed (Ω : Set (ℝ × ℝ)) :
    IsClosed (coordinateSobolev Ω : Set (coordinateJet Ω)) := by
  simp only [coordinateSobolev, Submodule.coe_iInf]
  exact isClosed_iInter fun φ ↦ isClosed_iInter fun i ↦ (weakDerivativeConstraint φ i).isClosed_ker

instance coordinateSobolev_completeSpace (Ω : Set (ℝ × ℝ)) :
    CompleteSpace (coordinateSobolev Ω) :=
  (coordinateSobolev_isClosed Ω).completeSpace_coe

def coordinateSobolevInclusion (Ω : Set (ℝ × ℝ)) :
    coordinateSobolev Ω →L[ℂ] Lp ℂ 2 (volume.restrict Ω) :=
  (PiLp.proj 2 _ 0).comp (coordinateSobolev Ω).subtypeL

theorem coordinateSobolevInclusion_contracts (Ω : Set (ℝ × ℝ))
    (u : coordinateSobolev Ω) : ‖coordinateSobolevInclusion Ω u‖ ≤ ‖u‖ :=
  PiLp.norm_apply_le u.1 0

theorem coordinateSobolevInclusion_injective {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) :
    Function.Injective (coordinateSobolevInclusion Ω) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro u hu
  have hzero : u.1 0 = 0 := hu
  have hd : ∀ i : Fin 2, u.1 i.succ = 0 := by
    intro i
    apply coordinateTestL2_separates hΩ
    intro φ
    have h := (coordinateSobolev_mem_iff u.1).mp u.2 φ i
    simpa [hzero] using h
  apply Subtype.ext
  apply PiLp.ext
  intro i
  fin_cases i
  · exact hzero
  · exact hd 0
  · exact hd 1

end SelbergZeta
