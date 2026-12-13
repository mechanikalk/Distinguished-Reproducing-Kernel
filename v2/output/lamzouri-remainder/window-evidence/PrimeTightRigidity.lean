import PrimeThreeDimension
import PrimeThreeBounds

/-!
# Rigidity in dimension four over the harmonic field

A sixteen-cycle forces a nonzero eigenspace for the fourth power with
eigenvalue squaring to minus one. The cycle dimension bound applied on
that invariant subspace fills the entire space. For affine actions the
same conclusion holds on centered coordinates after descent to the field.
-/

namespace CompactDualSpectrum.Tight

open CompactDualSpectrum.Direct (H)
open CompactDualSpectrum.Three (sixteen_dimension descend_exact exact_iterate embed)

variable {V : Type*} [AddCommGroup V] [Module H V] [FiniteDimensional H V]

private theorem full_eigenspace (hd : Module.finrank H V = 4) (A : Module.End H V)
    {i : H} (hi : i^2 = -1) {y : V} (hy : y ≠ 0) (he : (A^4) y = i • y) :
    A^4 = i • (1 : Module.End H V) := by
  let W := (A^4).eigenspace i
  let u : W := ⟨y, Module.End.mem_eigenspace_iff.mpr he⟩
  have stable : ∀ z ∈ W, A z ∈ W := by
    intro z hz
    apply Module.End.mem_eigenspace_iff.mpr
    rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply,
      Module.End.mem_eigenspace_iff.mp hz, map_smul]
  have hneg : (A^8) y = -y := by
    rw [show 8 = 4 + 4 by rfl, pow_add, Module.End.mul_apply, he, map_smul,
      he, smul_smul, ← sq, hi, neg_one_smul]
  have h16 : (A.restrict stable ^ 16) u = u := by
    rw [Module.End.pow_restrict 16 stable]
    apply Subtype.ext
    change (A^16) y = y
    rw [show 16 = 8 + 8 by rfl, pow_add, Module.End.mul_apply, hneg, map_neg, hneg, neg_neg]
  have h8 : (A.restrict stable ^ 8) u ≠ u := by
    rw [Module.End.pow_restrict 8 stable]
    intro h
    have heq : -y = y := hneg.symm.trans (congrArg Subtype.val h)
    apply smul_ne_zero (two_ne_zero : (2 : H) ≠ 0) hy
    rw [two_smul, add_eq_zero_iff_eq_neg]
    exact heq.symm
  have hdim := sixteen_dimension (A.restrict stable) u h16 h8
  have htop : W = ⊤ := Submodule.eq_top_of_finrank_eq
    (W.finrank_le.antisymm (hd.le.trans hdim))
  apply LinearMap.ext
  intro z
  have hz : z ∈ W := htop.symm ▸ Submodule.mem_top
  exact Module.End.mem_eigenspace_iff.mp hz

/-- One cycle of exact length sixteen forces the fourth power on every vector. -/
theorem fourth_scalar (hd : Module.finrank H V = 4) (A : Module.End H V) (x : V)
    (h16 : (A^16) x = x) (h8 : (A^8) x ≠ x) :
    ∃ i : H, i^2 = -1 ∧ A^4 = i • (1 : Module.End H V) := by
  let i : H := ⟨Complex.I, Direct.H_root (m := 1) odd_one Complex.I_pow_four⟩
  have hi : i^2 = -1 := Subtype.ext Complex.I_sq
  let w := (A^8) x - x
  have hw : w ≠ 0 := sub_ne_zero.mpr h8
  have hw8 : (A^8) w = -w := by
    unfold w
    rw [map_sub, ← Module.End.mul_apply, ← pow_add, show 8+8 = (16 : ℕ) by rfl,
      h16, neg_sub]
  by_cases h : (A^4) w + i • w = 0
  · have hi' : (-i)^2 = -1 := by rw [neg_sq, hi]
    refine ⟨-i, hi', full_eigenspace hd A hi' hw ?_⟩
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left h
  · refine ⟨i, hi, full_eigenspace hd A hi h ?_⟩
    rw [map_add, map_smul, ← Module.End.mul_apply, ← pow_add,
      show 4+4 = (8 : ℕ) by rfl, hw8, smul_add, smul_smul, ← sq, hi,
      neg_one_smul, add_comm]

/-- Only the coordinate differences from the fixed point need lie in H. -/
theorem affine_fourth_centered {A : Type*} (v : A → Fin 4 → ℂ)
    (hi : Function.Injective v) (f : A → A) (o : A) (ho : f o = o)
    (hv : ∀ P j, (v P - v o) j ∈ H)
    (x : A) (h16 : f^[16] x = x) (h8 : f^[8] x ≠ x)
    (T : Module.End ℂ (Fin 4 → ℂ)) (b : Fin 4 → ℂ)
    (step : ∀ P, T (v P) + b = v (f P)) :
    ∃ i : ℂ, i^2 = -1 ∧ ∀ P, v (f^[4] P) - v o = i • (v P - v o) := by
  let w : A → Fin 4 → H := fun P j => ⟨(v P - v o) j, hv P j⟩
  have action (P : A) : T (embed H (w P)) = embed H (w (f P)) := by
    change T (v P - v o) = v (f P) - v o
    rw [map_sub, ← add_sub_add_right_eq_sub _ _ b, step P, step o, ho]
  obtain ⟨B, hb⟩ := descend_exact H w f T action
  have ret := exact_iterate w f B hb 16 x
  rw [h16] at ret
  have move : (B^8) (w x) ≠ w x := by
    rw [exact_iterate w f B hb]
    intro he
    have h : v (f^[8] x) - v o = v x - v o := congrArg (embed H) he
    exact h8 (hi (sub_left_inj.mp h))
  obtain ⟨i, hi', he⟩ := fourth_scalar (by simp) B (w x) ret move
  refine ⟨i, ?_, ?_⟩
  · exact_mod_cast hi'
  · intro P
    have h := exact_iterate w f B hb 4 P
    rw [he, LinearMap.smul_apply, Module.End.one_apply] at h
    exact congrArg (embed H) h.symm

/-- The same fourth-power law for an embedding with entries in H. -/
theorem affine_fourth {A : Type*} (v : A → Fin 4 → ℂ) (hv : ∀ P j, v P j ∈ H)
    (hi : Function.Injective v) (f : A → A) (o : A) (ho : f o = o)
    (x : A) (h16 : f^[16] x = x) (h8 : f^[8] x ≠ x)
    (T : Module.End ℂ (Fin 4 → ℂ)) (b : Fin 4 → ℂ)
    (step : ∀ P, T (v P) + b = v (f P)) :
    ∃ i : ℂ, i^2 = -1 ∧ ∀ P, v (f^[4] P) - v o = i • (v P - v o) :=
  affine_fourth_centered v hi f o ho (fun P j => H.sub_mem (hv P j) (hv o j))
    x h16 h8 T b step

#print axioms fourth_scalar
#print axioms affine_fourth_centered
#print axioms affine_fourth

end CompactDualSpectrum.Tight
