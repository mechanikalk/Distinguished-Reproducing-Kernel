import PrimePlaneRoots
import PrimePlaneAverage
import PrimePlanePeriod
import PrimeTransportOrder
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# A dimension bound from the Fourier support of a projective orbit

A translation orbit is normalized to close after n steps. Doubling sends
the i-th vector to a nonzero multiple b_i of the 2i-th vector. We require
neither constancy of this multiplier nor a matrix relation on the ambient
space. One frequency of the multiplier gives a shift of Fourier support.
-/

namespace CompactDualSpectrum.Plane

variable {d n : ℕ}
abbrev Space (d : ℕ) := Fin d → ℂ

private theorem root_ne_zero (hn : 0 < n) {u : ℂ} (hu : u ^ n = 1) : u ≠ 0 := by
  intro h
  rw [h, zero_pow hn.ne'] at hu
  exact zero_ne_one hu

private theorem detect_vector (hn : 0 < n) (A : Module.End ℂ (Space d))
    (w : Space d) (hw : w ≠ 0) :
    ∃ u : ℂ, u^n = 1 ∧ avg A n u w ≠ 0 := by
  obtain ⟨j,hj⟩ : ∃ j, w j ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  obtain ⟨u,hu,hs⟩ := fourier_nonzero hn (fun i => ((A^i) w) j)
    (by simpa only [pow_zero, Module.End.one_apply] using hj)
  refine ⟨u,hu,fun h => hs ?_⟩
  rw [avg_apply] at h
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using
    congrFun h j

/-- Fourier projection of the doubled orbit, evaluated at the shifted frequency. -/
theorem double_projection (hn : 0 < n) (A B : Module.End ℂ (Space d))
    (v : Space d) (hv : (A^n) v = v) (b : ℕ → ℂ)
    (hb : ∀ i, B ((A^i) v) = b i • (A^(2*i)) v)
    (r u : ℂ) (hu : u^n = 1) :
    avg A n u (B (avg A n (r*u^2) v)) =
      (∑ i ∈ Finset.range n, r^i * b i) • avg A n u v := by
  rw [avg_apply A n (r*u^2), map_sum, map_sum, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, hb, map_smul, map_smul, avg_shift A hn hu hv, smul_smul, smul_smul]
  have he : (r*u^2)^i * (b i * (u⁻¹)^(2*i)) = r^i * b i := by
    rw [mul_pow, ← pow_mul, inv_pow, mul_assoc, mul_left_comm (u^(2*i)),
      mul_inv_cancel₀ (pow_ne_zero _ (root_ne_zero hn hu)), mul_one]
  rw [mul_assoc, he]

/-- A mode away from the sole possible fixed frequency exists whenever
the initial line moves. Detect it by projecting the difference A v - r v. -/
private theorem first_mode (hn : 0 < n) (A : Module.End ℂ (Space d))
    (v : Space d) (hv : (A^n) v = v) (r : ℂ) (hne : A v ≠ r • v) :
    ∃ u : ℂ, u^n = 1 ∧ avg A n u v ≠ 0 ∧ r*u ≠ 1 := by
  obtain ⟨u,hu,h⟩ := detect_vector hn A (A v - r • v) (sub_ne_zero.mpr hne)
  have he := avg_shift A hn hu hv 1
  rw [pow_one, pow_one] at he
  rw [map_sub, he, map_smul] at h
  refine ⟨u,hu,?_,?_⟩
  · intro hz
    rw [hz, smul_zero, smul_zero, sub_self] at h
    exact h rfl
  · intro hz
    rw [inv_eq_of_mul_eq_one_left hz, sub_self] at h
    exact h rfl

open CompactDualSpectrum.GridComparison

private theorem distinct_powers (hp : n.Prime) {q : ℂ} (hq : q^n = 1) (hneq : q ≠ 1) :
    Function.Injective (fun i : Fin (orderOf (2 : ZMod n)) => q^(2^i.val)) := by
  letI : Fact n.Prime := ⟨hp⟩
  have ho : orderOf q = n := orderOf_eq_prime hq hneq
  have hf : IsOfFinOrder q := isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hp.pos,hq⟩
  intro i j he
  have hm := hf.pow_eq_pow_iff_modEq.mp he
  rw [ho, ← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at hm
  exact Fin.ext (pow_injOn_Iio_orderOf (x := (2 : ZMod n)) i.isLt j.isLt hm)

/-- First normalize the orbit of the translation. For the normalized lift the
Fourier support has at least ord_n(2) distinct eigenvalues. The ambient
endomorphisms need not be invertible off the orbit. -/
theorem normalized_dimension (hp : n.Prime) (A B : Module.End ℂ (Space d))
    (v : Space d) (hv : (A^n) v = v) (hne : ∀ a : ℂ, a ≠ 0 → A v ≠ a • v)
    (b : ℕ → ℂ) (hb0 : b 0 ≠ 0) (hb : ∀ i, B ((A^i) v) = b i • (A^(2*i)) v) :
    orderOf (2 : ZMod n) ≤ d := by
  have hn := hp.pos
  obtain ⟨r, hr, hsum⟩ := fourier_nonzero hn b hb0
  obtain ⟨u, hu, ha, hru⟩ := first_mode hn A v hv r (hne r (root_ne_zero hn hr))
  let g : ℕ → ℂ := fun i => (fun z : ℂ => r*z^2)^[i] u
  have gs (i : ℕ) : g (i+1) = r*(g i)^2 := Function.iterate_succ_apply' _ _ _
  have supp (i : ℕ) : (g i)^n = 1 ∧ avg A n (g i) v ≠ 0 := by
    induction i with
    | zero => rw [show g 0 = u from rfl]; exact ⟨hu,ha⟩
    | succ i ih =>
      rw [gs]
      refine ⟨?_,?_⟩
      · rw [mul_pow, hr, pow_right_comm, ih.1, one_pow, mul_one]
      · intro h
        have hp := double_projection hn A B v hv b hb r (g i) ih.1
        rw [h, map_zero, map_zero] at hp
        exact (smul_ne_zero hsum ih.2) hp.symm
  have orbit (i : ℕ) : r*g i = (r*u)^(2^i) := by
    induction i with
    | zero => simp [g]
    | succ i ih =>
      rw [gs, pow_succ (2:ℕ) i, pow_mul, ← ih]
      ring
  have hrn : (r*u)^n = 1 := by rw [mul_pow, hr, hu, mul_one]
  let m := orderOf (2 : ZMod n)
  have inj : Function.Injective (fun i : Fin m => (g i.val)⁻¹) := by
    intro i j he
    apply distinct_powers hp hrn hru
    change (r*u)^(2^i.val) = (r*u)^(2^j.val)
    rw [← orbit, ← orbit, show g i.val = g j.val from inv_injective he]
  have li := A.eigenvectors_linearIndependent' _ inj
    (fun i : Fin m => avg A n (g i.val) v) (fun i =>
      ⟨Module.End.mem_eigenspace_iff.mpr (avg_eigen A hn (supp i.val).1 hv),
        (supp i.val).2⟩)
  have le := li.fintype_card_le_finrank
  simpa only [Space, Module.finrank_pi, Fintype.card_fin, m] using le

#print axioms double_projection
#print axioms normalized_dimension

end CompactDualSpectrum.Plane
