import Drk.Papers.NoFreeParameters.SectionFrameReconstruction
import Drk.Papers.DistinguishedReproducingKernel.Analytic

/-!
Recover the relationship between represented source and transported label
actions from their produced sections, in arbitrary finite dimension.

Nonzero-degree kernel sections have injective labels. Consequently finitely
many coordinate-section tests determine G U = U F. The tests may be taken at
any nonzero radius, including one half inside the noncompact ball. Their
pointwise presentation limits suffice: spatial derivatives are applied only
AFTER equality of the produced functions, never exchanged with a limit.

These bridges do not infer covariance of arbitrary presentation stages from
Realizes alone. That calculation belongs to the same generated evaluation
rule. They also do not add an ordered frame to a one-anchor test packet: the
coordinate sections are operator-identification probes, not extra packet data.
-/

noncomputable section
namespace Drk.FPL.SectionActionIdentification

open Matrix Filter Topology KernelJetCarrier KernelSectionTransport
open SectionFrameReconstruction

/-- The calculated spatial decoder makes nonzero-degree section labels unique. -/
-- Review role: BRIDGE | SectionActionIdentification.kernelSection_injective
theorem kernelSection_injective {n : ℕ} (compact : Bool) (p : ℕ) (hp : p ≠ 0) :
    Function.Injective (kernelSection compact p : Vec n → Section n) := by
  intro v w h
  have he := congrArg (labelFromSection p) h
  simpa only [labelFromSection_kernelSection compact p hp] using he

/-- The label-action relation is recovered from the exact produced sections. -/
-- Review role: BRIDGE | SectionActionIdentification.label_intertwining_iff_sections
theorem label_intertwining_iff_sections {n : ℕ}
    (compact : Bool) (p : ℕ) (hp : p ≠ 0)
    (U : Matrix (Fin n) (Fin n) ℂ) (F G : Vec n → Vec n) (w : Vec n) :
    G (U.mulVec w) = U.mulVec (F w) ↔
      kernelSection compact p (G (U.mulVec w)) =
        pullback U (kernelSection compact p (F w)) := by
  rw [pullback_section]
  exact (kernelSection_injective compact p hp).eq_iff.symm

/-- Finite interior section probes characterize the full matrix relation.
This does not presume that those probes are contained in a symmetric packet. -/
-- Review role: BRIDGE | SectionActionIdentification.intertwining_iff_coordinate_sections
theorem intertwining_iff_coordinate_sections {n : ℕ}
    (compact : Bool) (p : ℕ) (hp : p ≠ 0)
    (F G U : Matrix (Fin n) (Fin n) ℂ) (r : ℂ) (hr : r ≠ 0) :
    G * U = U * F ↔ ∀ j : Fin n,
      pullback G (pullback U (kernelSection compact p (Pi.single j r))) =
        pullback U (pullback F (kernelSection compact p (Pi.single j r))) := by
  constructor
  · intro h j
    simp only [pullback_section, mulVec_mulVec, h]
  · intro h
    ext i j
    have he := h j
    simp only [pullback_section, mulVec_mulVec] at he
    have hv := (kernelSection_injective compact p hp) he
    have hc := congrFun hv i
    simp only [mulVec, dotProduct, Pi.single_apply] at hc
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at hc
    exact mul_right_cancel₀ hr hc

/-- Fixed-coordinate pullback is continuous for pointwise section convergence. -/
-- Review role: SUPPORT | SectionActionIdentification.continuous_pullback
theorem continuous_pullback {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) :
    Continuous (pullback U : Section n → Section n) := by
  apply continuous_pi
  intro z
  exact continuous_apply (U.conjTranspose.mulVec z)

/-- Computed covariance at presentation stages passes to the produced sections.
Only fixed-input convergence is used, with no phase-family regularity. -/
-- Review role: BRIDGE | SectionActionIdentification.intertwining_of_section_limits
theorem intertwining_of_section_limits {n : ℕ} {I : Type*}
    (compact : Bool) (p : ℕ) (hp : p ≠ 0)
    (F G U : Matrix (Fin n) (Fin n) ℂ) (r : ℂ) (hr : r ≠ 0)
    (l : Filter I) [NeBot l]
    (source moved : Fin n → I → Section n)
    (hsource : ∀ j, Tendsto (source j) l
      (𝓝 (pullback F (kernelSection compact p (Pi.single j r)))))
    (hmoved : ∀ j, Tendsto (moved j) l
      (𝓝 (pullback G (pullback U (kernelSection compact p (Pi.single j r))))))
    (hstage : ∀ j, ∀ᶠ k in l, moved j k = pullback U (source j k)) :
    G * U = U * F := by
  apply (intertwining_iff_coordinate_sections compact p hp F G U r hr).mpr
  intro j
  have hlim := ((continuous_pullback U).tendsto _).comp (hsource j)
  have heq : Tendsto (moved j) l
      (𝓝 (pullback U (pullback F (kernelSection compact p (Pi.single j r))))) :=
    hlim.congr' (by filter_upwards [hstage j] with k hk; exact hk.symm)
  exact tendsto_nhds_unique (hmoved j) heq

end Drk.FPL.SectionActionIdentification
