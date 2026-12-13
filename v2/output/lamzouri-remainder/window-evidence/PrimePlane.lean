import PrimePlaneJoint
import PrimePlaneKernel
import PrimePlaneScalars
import PrimePlaneSharp
import PrimePlaneSolinas
import PrimeCompressedAction

/-!
# P-256 and the complex projective plane

The translation and scalar constructions are separate. Demanding a
single nonconstant projective representation for translation by G and
doubling gives an exact minimum on the number of homogeneous coordinates.
-/
namespace CompactDualSpectrum.Plane

open CompactDualSpectrum.GridComparison
open CompactDualSpectrum.Transport (basePoint base_order order_prime card_points)
local instance : Fact pR.Prime := ⟨p256_field_prime⟩

variable {d : ℕ}

/-- This test deliberately allows a projection to identify points.
Only nonconstancy and the two intertwining equations are required. -/
def HasActions (d : ℕ) : Prop :=
  ∃ (f : P256.E.Point → Projectivization ℂ (Space d))
    (T B : Module.End ℂ (Space d)) (ht : Function.Injective T) (hb : Function.Injective B),
    (∃ P, f P ≠ f 0) ∧
    (∀ P, Projectivization.map T ht (f P) = f (P+basePoint)) ∧
    (∀ P, Projectivization.map B hb (f P) = f ((2 : ℕ) • P))

private theorem gen_ne_zero : basePoint ≠ 0 := by
  intro h
  have ho := base_order
  rw [h, addOrderOf_zero] at ho
  exact order_prime.ne_one ho.symm

theorem HasActions.lower (h : HasActions d) : (nR-1)/2 ≤ d := by
  obtain ⟨f,T,B,ht,hb,⟨P,hP⟩,hT,hB⟩ := h
  have hp : (Nat.card P256.E.Point).Prime := by rw [card_points]; exact order_prime
  have step (x y : P256.E.Point) (he : f x = f y) : f (x+basePoint) = f (y+basePoint) := by
    rw [← hT, ← hT, he]
  rcases PrimeDistance.step_rigidity hp gen_ne_zero f step with hc | hi
  · exact (hP (hc P)).elim
  exact joint_dimension f hi T B ht hb hT hB

/-- A compression to the complex projective plane with both update rules
must identify every rational point with the identity. -/
theorem CP2_constant (f : P256.E.Point → CP2)
    (T B : Module.End ℂ (Space 3)) (ht : Function.Injective T) (hb : Function.Injective B)
    (shift : ∀ P, Projectivization.map T ht (f P) = f (P+basePoint))
    (double : ∀ P, Projectivization.map B hb (f P) = f ((2 : ℕ) • P)) :
    ∀ P, f P = f 0 := by
  intro P
  by_contra h
  have m : HasActions 3 := ⟨f,T,B,ht,hb,⟨P,h⟩,shift,double⟩
  exact (by decide +kernel : ¬ (nR-1)/2 ≤ 3) m.lower

private theorem lift_exact (v : P256.E.Point → Space d)
    (T B : Space d ≃ₗ[ℂ] Space d) (hv : ∀ P, v P ≠ 0)
    (sep : ∀ P Q (a : ℂ), a ≠ 0 → v P = a • v Q → P = Q)
    (hT : ∀ P, T (v P) = v (P+basePoint))
    (hB : ∀ P, B (v P) = v ((2 : ℕ) • P)) : HasActions d := by
  let f := fun P => Projectivization.mk ℂ (v P) (hv P)
  refine ⟨f,T.toLinearMap,B.toLinearMap,T.injective,B.injective,⟨basePoint,?_⟩,?_,?_⟩
  · intro he
    obtain ⟨a,ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp he
    exact gen_ne_zero (sep _ _ _ (fun h => hv _ (by rw [← ha, h, zero_smul])) ha.symm)
  · intro P
    unfold f
    rw [Projectivization.map_mk, Projectivization.mk_eq_mk_iff']
    exact ⟨1, by rw [one_smul]; exact (hT P).symm⟩
  · intro P
    unfold f
    rw [Projectivization.map_mk, Projectivization.mk_eq_mk_iff']
    exact ⟨1, by rw [one_smul]; exact (hB P).symm⟩

/-- Sharp minimum in homogeneous coordinates. Projective dimension is one less. -/
theorem exact_minimum : IsLeast {d | HasActions d} ((nR-1)/2) := by
  refine ⟨?_,fun _ h => HasActions.lower h⟩
  obtain ⟨v,T,B,hv,hs,ht,hb⟩ := sharp_model_equiv
  exact lift_exact v T B hv hs ht hb

#print axioms HasActions.lower
#print axioms CP2_constant
#print axioms exact_minimum

/-- On the translation conic the complex kernel distinguishes every point.
Taking the magnitude already identifies each pair of opposite points. -/
theorem conic_kernel_on_curve :
    ∃ z : P256.E.Point → ℂ, Function.Injective (conicPoint ∘ z) ∧
      z 0 = 1 ∧ (∀ P Q, z (P+Q) = z P * z Q) ∧
      (∀ P, quadraticResponse (z P) ≠ 0) ∧
      Function.Injective (quadraticResponse ∘ z) ∧
      ∀ P, P ≠ 0 → quadraticResponse (z (-P)) ≠ quadraticResponse (z P) ∧
        ‖quadraticResponse (z (-P))‖ = ‖quadraticResponse (z P)‖ := by
  obtain ⟨z,hi,h0,ha,_⟩ := exists_phase
  let χ : AddChar P256.E.Point ℂ := ⟨z,h0,ha⟩
  have hr (P : P256.E.Point) : z P ^ nR = 1 := by
    have hd := addOrderOf_dvd_natCard P
    rw [card_points] at hd
    have he : nR • P = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp hd
    have hc := χ.map_nsmul_eq_pow nR P
    rw [he] at hc
    exact hc.symm.trans h0
  refine ⟨z,conic_injective.comp hi,h0,ha,fun P => quadraticResponse_ne_zero (hr P),?_,?_⟩
  · exact fun P Q he => hi ((quadraticResponse_inj (hr P) (hr Q)).mp he)
  · intro P hp
    have he : z (-P) * z P = 1 := by rw [← ha, neg_add_cancel, h0]
    rw [← inv_eq_of_mul_eq_one_left he]
    exact (quadraticResponse_inverse_pair (hr P) (fun h => hp (hi (h.trans h0.symm)))).2

#print axioms conic_kernel_on_curve

end CompactDualSpectrum.Plane
