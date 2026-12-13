import PrimeTransportProjective
import PrimeTransportRecurrence
import PrimeTransportGenerator

/-!
# Adic translations cannot realize the public cycle

The determinant of a direction with its j-th matrix iterate obeys a
second-order recurrence. Its odd-indexed terms cannot vanish at an index
congruent to one modulo 48 if the first step moves the direction.
-/

namespace CompactDualSpectrum.Transport

open CompactDualSpectrum.GridComparison
local instance : Fact pR.Prime := ⟨p256_field_prime⟩

private theorem odd_return (z : ℕ → ℚ_[3]) (T D : ℚ_[3]) (hD : D ≠ 0)
    (hz : z 0 = 0) (hone : z 1 ≠ 0)
    (rec : ∀ j, z (j+2) = T*z (j+1)-D*z j) (k : ℕ) :
    z (48*k+1) ≠ 0 := by
  let s := fun m => z (2*m+1)
  have hi : s 1 = (T^2-D)*s 0 := by
    change z 3 = (T^2-D)*z 1
    rw [rec 1, rec 0, hz]
    ring
  have hs : ∀ m, s (m+2) = (T^2-2*D)*s (m+1)-D^2*s m := by
    intro m
    let j := 2*m+1
    have he : z (j+4) = (T^2-2*D)*z (j+2)-D^2*z j := by
      rw [rec (j+2), rec (j+1), rec j]
      ring
    simpa only [s, show 2*(m+2)+1 = j+4 by unfold j; omega,
      show 2*(m+1)+1 = j+2 by unfold j; omega] using he
  rw [show 48*k+1 = 2*(24*k)+1 by ring]
  exact recurrence_nonzero s T D hD hone hi hs k

theorem AdicModel.return_fixed {A : Type*} {f : A → A}
    (model : AdicModel f) (x : A) (k : ℕ) (hx : f^[48*k+1] x = x) : f x = x := by
  obtain ⟨X,Y,a,b,c,d,sep,step⟩ := model
  by_contra hne
  have hd : a*d-b*c ≠ 0 := by
    intro he
    have hf : f (f x) = f x :=
      (mobius_collision f X Y sep a b c d step _ _).mpr (Or.inl he)
    rw [Function.iterate_succ_apply, Function.iterate_fixed hf] at hx
    exact hne hx
  let L := fun w : ℚ_[3] × ℚ_[3] => (a*w.1+b*w.2, c*w.1+d*w.2)
  let q := fun j : ℕ => L^[j] (X x,Y x)
  have qs (j : ℕ) : q (j+1) = L (q j) := Function.iterate_succ_apply' _ _ _
  have hq (j : ℕ) : ∃ t : ℚ_[3], t ≠ 0 ∧
      X (f^[j] x) = t*(q j).1 ∧ Y (f^[j] x) = t*(q j).2 := by
    induction j with
    | zero => exact ⟨1,one_ne_zero,by simp [q],by simp [q]⟩
    | succ j ih =>
      obtain ⟨t,ht,hu,hv⟩ := ih
      obtain ⟨w,hw,hX,hY⟩ := step (f^[j] x)
      refine ⟨w*t, mul_ne_zero hw ht, ?_, ?_⟩
      · rw [Function.iterate_succ_apply', qs, hX, hu, hv]
        unfold L
        ring
      · rw [Function.iterate_succ_apply', qs, hY, hu, hv]
        unfold L
        ring
  let z := fun j => (q j).1 * Y x - (q j).2 * X x
  have hz (j : ℕ) : z j = 0 ↔ f^[j] x = x := by
    obtain ⟨t,ht,hu,hv⟩ := hq j
    have h : t * z j = X (f^[j] x)*Y x - Y (f^[j] x)*X x := by
      unfold z
      rw [hu, hv]
      ring
    rw [← mul_eq_zero_iff_left ht, h, sub_eq_zero]
    exact ⟨sep _ _, fun h => by rw [h, mul_comm]⟩
  have hrec (j : ℕ) : z (j+2) = (a+d)*z (j+1)-(a*d-b*c)*z j := by
    unfold z
    rw [qs (j+1), qs j]
    unfold L
    ring
  exact odd_return z (a+d) (a*d-b*c) hd ((hz 0).mpr rfl)
    (fun h => hne ((hz 1).mp h)) hrec k ((hz _).mpr hx)

/-- A point of the supplied order gives an obstructing cycle on its own. -/
theorem adic_no_translate {A : Type*} [AddCommGroup A] (G : A)
    (ho : addOrderOf G = nR) : ¬ AdicModel (fun P : A => P+G) := by
  intro model
  have h : (fun P : A => P+G)^[48*(nR/48)+1] 0 = 0 := by
    rw [iterate_translate, ← addOrderOf_dvd_iff_nsmul_eq_zero, ho]
    decide +kernel
  have hG : 0 + G = 0 := model.return_fixed 0 (nR/48) h
  rw [zero_add] at hG
  rw [hG, addOrderOf_zero] at ho
  exact (show 1 ≠ nR by decide +kernel) ho

theorem p256_no_adic_translate :
    ¬ AdicModel (fun P : P256.E.Point => P+basePoint) :=
  adic_no_translate basePoint base_order

theorem p256_no_finite_double (r : ℕ) :
    ¬ FiniteModel r (fun P : P256.E.Point => (2 : ℕ) • P) :=
  finite_no_double basePoint base_order r

theorem p256_no_finite_translate (r : ℕ) :
    ¬ FiniteModel r (fun P : P256.E.Point => P+basePoint) :=
  finite_no_translate basePoint base_order r

#print axioms AdicModel.return_fixed
#print axioms p256_no_adic_translate
#print axioms p256_no_finite_double
#print axioms p256_no_finite_translate

end CompactDualSpectrum.Transport
