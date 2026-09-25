import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
The balanced (unimodular) transport: a conditional selection theorem.

Suppose the return generator `Q` has the form forced by horizontal symmetry
(C6 with naturality, Schur): `Q p = a p` on the basepoint line and
`Q w = b w` on a complement `W`. Then

  `tr Q = a + (n − 1) b`.

If moreover the whole-space quadratic return holds, `Q² = −ω²·1` with
`ω ≠ 0`, then `a² = b² = −ω²`. Adding tracelessness (`det e^{tQ} = 1` for all
`t`, i.e. no free overall phase in the transport) gives `a = −(n−1) b` with
`a = ±b`, hence `n = 2`.

The trace condition is an INPUT here, not a clause of the datum. On `CH²`
the computed geometric generator is the common phase `iκ·1`, with trace
`2iκ ≠ 0`; the traceless representative is `diag(iκ, −iκ)`, which moves the
basepoint identically and conjugates the phase on the horizontal line. See
`CH2Model.balanced` for the model side. Whether the datum selects the
balanced representative is the same open question as the phase-transport
versus residue-absorption reading of the return on `W`.
-/

noncomputable section

namespace Drk.FPL.BalancedTransport

open Module LinearMap

variable {H : Type*} [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H]

/-- The eigen-split of a generator: `a` on the basepoint line, `b` on a complement `W`. -/
structure Split (Q : H →ₗ[ℂ] H) (p : H) (W : Submodule ℂ H) (a b : ℂ) : Prop where
  p_ne : p ≠ 0
  compl : IsCompl (Submodule.span ℂ {p}) W
  vert : Q p = a • p
  horiz : ∀ w ∈ W, Q w = b • w

namespace Split

variable {Q : H →ₗ[ℂ] H} {p : H} {W : Submodule ℂ H} {a b : ℂ}

/-- The projection onto the basepoint line along `W`. -/
def proj (h : Split Q p W a b) : H →ₗ[ℂ] H :=
  (Submodule.span ℂ {p}).subtype ∘ₗ Submodule.linearProjOfIsCompl _ _ h.compl

omit [FiniteDimensional ℂ H] in
theorem proj_apply_left (h : Split Q p W a b) (u : H) (hu : u ∈ Submodule.span ℂ {p}) :
    h.proj u = u := by
  unfold proj
  simp only [LinearMap.comp_apply]
  rw [show u = ((⟨u, hu⟩ : Submodule.span ℂ {p}) : H) from rfl,
    Submodule.linearProjOfIsCompl_apply_left]
  rfl

omit [FiniteDimensional ℂ H] in
theorem proj_apply_right (h : Split Q p W a b) (w : H) (hw : w ∈ W) : h.proj w = 0 := by
  unfold proj
  simp only [LinearMap.comp_apply]
  rw [Submodule.linearProjOfIsCompl_apply_right' h.compl w hw]
  rfl

omit [FiniteDimensional ℂ H] in
theorem apply_span (h : Split Q p W a b) (u : H) (hu : u ∈ Submodule.span ℂ {p}) :
    Q u = a • u := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
  rw [map_smul, h.vert, smul_comm]

omit [FiniteDimensional ℂ H] in
/-- `Q = b·1 + (a − b)·P` with `P` the projection onto the basepoint line. -/
theorem eq_smul_add (h : Split Q p W a b) :
    Q = b • LinearMap.id + (a - b) • h.proj := by
  ext x
  obtain ⟨u, v, hx, -⟩ := Submodule.existsUnique_add_of_isCompl h.compl x
  rw [← hx]
  have hpu : h.proj u = u := h.proj_apply_left u u.2
  have hpv : h.proj v = 0 := h.proj_apply_right v v.2
  have hQu : Q u = a • u := h.apply_span u u.2
  have hQv : Q v = b • v := h.horiz v v.2
  rw [map_add, hQu, hQv, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.id_apply, map_add, hpu, hpv, add_zero, smul_add, sub_smul]
  abel

theorem trace_proj (h : Split Q p W a b) : LinearMap.trace ℂ H h.proj = 1 := by
  unfold proj
  rw [LinearMap.trace_comp_comm', Submodule.linearProjOfIsCompl_comp_subtype,
    LinearMap.trace_id, finrank_span_singleton h.p_ne]
  simp

/-- The trace formula `tr Q = a + (n − 1) b`, written without natural subtraction. -/
theorem trace_add (h : Split Q p W a b) :
    LinearMap.trace ℂ H Q + b = a + (finrank ℂ H : ℂ) * b := by
  rw [h.eq_smul_add, map_add, map_smul, map_smul, LinearMap.trace_id, h.trace_proj]
  simp only [smul_eq_mul, mul_one]
  ring

theorem finrank_pos (h : Split Q p W a b) : 0 < finrank ℂ H :=
  Module.finrank_pos_iff_exists_ne_zero.mpr ⟨p, h.p_ne⟩

/-- **Balanced selection.** Horizontal symmetry (`Split`), `a² = b²` with `b ≠ 0`, and
tracelessness force `n = 2`. -/
theorem finrank_eq_two (h : Split Q p W a b) (hsq : a ^ 2 = b ^ 2) (hb : b ≠ 0)
    (htr : LinearMap.trace ℂ H Q = 0) : finrank ℂ H = 2 := by
  have ht := h.trace_add
  rw [htr, zero_add] at ht
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hab | hab
  · subst hab
    have : (finrank ℂ H : ℂ) * a = 0 := by linear_combination -ht
    rcases mul_eq_zero.mp this with h0 | h0
    · have : finrank ℂ H = 0 := by exact_mod_cast h0
      exact absurd this h.finrank_pos.ne'
    · exact absurd h0 hb
  · subst hab
    have : ((finrank ℂ H : ℂ) - 2) * b = 0 := by linear_combination -ht
    rcases mul_eq_zero.mp this with h0 | h0
    · have : (finrank ℂ H : ℂ) = 2 := by linear_combination h0
      exact_mod_cast this
    · exact absurd h0 hb

/-- The whole-space quadratic return `Q² = −ω²·1` gives `a² = b² = −ω²`, so the
balanced selection needs only tracelessness beyond the existing theorems. -/
theorem finrank_eq_two_of_quadratic (h : Split Q p W a b) {ω : ℂ} (hω : ω ≠ 0)
    (hsq : Q ∘ₗ Q = (-(ω ^ 2)) • LinearMap.id) (htr : LinearMap.trace ℂ H Q = 0) :
    finrank ℂ H = 2 := by
  have ha : a ^ 2 = -(ω ^ 2) := by
    have h1 := congrArg (fun f : H →ₗ[ℂ] H => f p) hsq
    simp only [LinearMap.comp_apply, h.vert, map_smul, LinearMap.smul_apply,
      LinearMap.id_apply, smul_smul] at h1
    have h2 : (a * a - -(ω ^ 2)) • p = 0 := by rw [sub_smul, h1, sub_self]
    rcases smul_eq_zero.mp h2 with h3 | h3
    · linear_combination h3
    · exact absurd h3 h.p_ne
  by_cases hW : W = ⊥
  · -- then `H` is the basepoint line and `tr Q = a ≠ 0`
    exfalso
    subst hW
    have htop : Submodule.span ℂ {p} = ⊤ := by
      have := h.compl.sup_eq_top
      rwa [sup_bot_eq] at this
    have hfin : finrank ℂ H = 1 := by
      rw [← finrank_top ℂ H, ← htop, finrank_span_singleton h.p_ne]
    have ht := h.trace_add
    rw [htr, hfin, zero_add] at ht
    have ha0 : a = 0 := by push_cast at ht; linear_combination -ht
    rw [ha0] at ha
    have : ω ^ 2 = 0 := by linear_combination ha
    exact hω (pow_eq_zero_iff two_ne_zero |>.mp this)
  · obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff W).mp hW
    have hb : b ^ 2 = -(ω ^ 2) := by
      have h1 := congrArg (fun f : H →ₗ[ℂ] H => f w) hsq
      simp only [LinearMap.comp_apply, h.horiz w hw, map_smul, LinearMap.smul_apply,
        LinearMap.id_apply, smul_smul] at h1
      have h2 : (b * b - -(ω ^ 2)) • w = 0 := by rw [sub_smul, h1, sub_self]
      rcases smul_eq_zero.mp h2 with h3 | h3
      · linear_combination h3
      · exact absurd h3 hw0
    have hb0 : b ≠ 0 := by
      intro h0
      rw [h0] at hb
      have : ω ^ 2 = 0 := by linear_combination hb
      exact hω (pow_eq_zero_iff two_ne_zero |>.mp this)
    exact h.finrank_eq_two (by rw [ha, hb]) hb0 htr

end Split

end Drk.FPL.BalancedTransport
