import PrimeDirectTrace
import PrimeDirectEight
import PrimePlaneConic

/-!
# Project from the fixed origin of the conic

The code X(z) = (1,z,z²) lies on a conic. Projection from X(p) uses
the two linear forms Y-pX and Z-pY. At X(z) these give
(z-p, (z-p)z). Thus any matrix taking the chosen points to the conic
and fixing X(p) projectively induces a fractional linear transformation
on all remaining parameters, with no global preservation assumption.
-/

namespace CompactDualSpectrum.Direct
open CompactDualSpectrum.Plane
open CompactDualSpectrum.GridComparison
open CompactDualSpectrum.Transport (basePoint base_order order_prime)
local instance : Fact pR.Prime := ⟨p256_field_prime⟩

abbrev V := Fin 3 → ℂ

private noncomputable def diff (p : ℂ) (i j : Fin 3) : V →ₗ[ℂ] ℂ where
  toFun v := v j - p * v i
  map_add' x y := by simp only [Pi.add_apply]; ring
  map_smul' c x := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private theorem eval_first (p z : ℂ) : diff p 0 1 (conicVec z) = z - p := by
  change z^1 - p * z^0 = _
  ring

private theorem eval_second (p z : ℂ) :
    diff p 1 2 (conicVec z) = (z - p) * z := by
  change z^2 - p * z^1 = _
  ring

private theorem decompose (p z : ℂ) :
    conicVec z = conicVec p + (z-p) • (![0,1,p] + z • ![0,0,1] : V) := by
  funext i
  fin_cases i <;> simp [conicVec]
  ring

private theorem coeffs (M : Module.End ℂ V) (p : ℂ)
    (L : V →ₗ[ℂ] ℂ) (h : L (M (conicVec p)) = 0) :
    ∃ a b : ℂ, ∀ z : ℂ, L (M (conicVec z)) = (z-p)*(a+b*z) := by
  refine ⟨L (M ![0,1,p]), L (M ![0,0,1]), fun z => ?_⟩
  rw [decompose p z, map_add, map_add, h, zero_add]
  simp only [map_smul, map_add, smul_eq_mul]
  ring

theorem projected {A : Type*} [Zero A] (f : A → A) (hf : Function.Injective f)
    (hf0 : f 0 = 0) (z : A → ℂ) (hi : Function.Injective z)
    (M : Module.End ℂ V)
    (step : ∀ x, ∃ t : ℂ, t ≠ 0 ∧ M (conicVec (z x)) = t • conicVec (z (f x))) :
    ∃ a b c d : ℂ, ∀ x, x ≠ 0 → ∃ u : ℂ, u ≠ 0 ∧
      a + b*z x = u ∧ c + d*z x = u * z (f x) := by
  let p := z 0
  obtain ⟨s,_,hs⟩ := step 0
  rw [hf0] at hs
  have h₁ : diff p 0 1 (M (conicVec (z 0))) = 0 := by
    rw [hs, map_smul, eval_first, show z 0 = p from rfl, sub_self, smul_zero]
  have h₂ : diff p 1 2 (M (conicVec (z 0))) = 0 := by
    rw [hs, map_smul, eval_second, show z 0 = p from rfl, sub_self, zero_mul, smul_zero]
  obtain ⟨a,b,h⟩ := coeffs M p _ h₁
  obtain ⟨c,d,g⟩ := coeffs M p _ h₂
  refine ⟨a,b,c,d,fun x hx => ?_⟩
  obtain ⟨t,ht,he⟩ := step x
  have hfx : z (f x) ≠ p := hi.ne (fun e => hx (hf (e.trans hf0.symm)))
  have e₁ := h (z x)
  have e₂ := g (z x)
  rw [he, map_smul, eval_first, smul_eq_mul] at e₁
  rw [he, map_smul, eval_second, smul_eq_mul] at e₂
  refine ⟨a+b*z x,?_,rfl,?_⟩
  · exact right_ne_zero_of_mul (e₁ ▸ mul_ne_zero ht (sub_ne_zero.mpr hfx) :
      (z x - p) * (a + b*z x) ≠ 0)
  · apply mul_left_cancel₀ (show z x - p ≠ 0 from sub_ne_zero.mpr (hi.ne hx))
    rw [← e₂, ← mul_assoc _ (a+b*z x), ← e₁, mul_assoc]

/-- Normalize a projective linear update on the encoded points only. -/
theorem conic_step {A : Type*} (z : A → ℂ) (f : A → A) (M : Module.End ℂ V)
    (hM : Function.Injective M)
    (rule : ∀ P, Projectivization.map M hM (conicPoint (z P)) = conicPoint (z (f P))) :
    ∀ P, ∃ t : ℂ, t ≠ 0 ∧ M (conicVec (z P)) = t • conicVec (z (f P)) := by
  intro P
  have he := rule P
  rw [conicPoint, conicPoint, Projectivization.map_mk, Projectivization.mk_eq_mk_iff'] at he
  obtain ⟨t, ht⟩ := he
  refine ⟨t,fun h => conic_nonzero (z P) (hM ?_),ht.symm⟩
  rw [← ht, h, zero_smul, map_zero]

private theorem iterate_step {A : Type*} (z : A → ℂ) (f : A → A) (M : Module.End ℂ V)
    (step : ∀ x, ∃ t : ℂ, t ≠ 0 ∧ M (conicVec (z x)) = t • conicVec (z (f x)))
    (k : ℕ) (x : A) :
    ∃ t : ℂ, t ≠ 0 ∧ (M^k) (conicVec (z x)) = t • conicVec (z (f^[k] x)) := by
  induction k with
  | zero => exact ⟨1, one_ne_zero, by simp⟩
  | succ k ih =>
    obtain ⟨s,hs,he⟩ := ih
    obtain ⟨t,ht,h⟩ := step (f^[k] x)
    refine ⟨s*t,mul_ne_zero hs ht,?_⟩
    rw [pow_succ', Module.End.mul_apply, he, map_smul, h, smul_smul,
      Function.iterate_succ_apply']

private theorem no_cycle {A : Type*} [Zero A] (L : Subfield ℂ) (hL : ∀ u ∈ L, u^2 ≠ (2 : ℂ))
    (z : A → ℂ) (hz : ∀ P, z P ∈ L) (hi : Function.Injective z)
    (f : A → A) (hF : Function.Injective f) (hF0 : f 0 = 0) (x : A) (hne : x ≠ 0)
    (ret : f^[8] x = x) (move : f^[4] x ≠ x)
    (a b c d : ℂ) (hd : ∀ P, P ≠ 0 → ∃ u : ℂ, u ≠ 0 ∧
      a+b*z P = u ∧ c+d*z P = u*z (f P)) : False := by
  let S := {P : A // P ≠ 0}
  let g := fun P : S => (⟨f P.val, fun he =>
    P.property (hF (he.trans hF0.symm))⟩ : S)
  have hg (P : S) (k : ℕ) : (g^[k] P).val = f^[k] P.val := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' f, ← ih]
  let G : S := ⟨x,hne⟩
  have h8 : g^[8] G = G := Subtype.ext ((hg G 8).trans ret)
  have h4 : g^[4] G ≠ G := fun he =>
    move ((hg G 4).symm.trans (congrArg Subtype.val he))
  exact no_eight_trace L hL g (fun P : S => z P.val) (fun P => hz _)
    (hi.comp Subtype.val_injective) G h8 h4 a b c d (fun P => hd P.val P.property)


/-- The field of the chart parameters is constrained even if the matrix
itself uses unrestricted complex entries. -/
theorem no_conic_double (L : Subfield ℂ) (hL : ∀ u ∈ L, u^2 ≠ (2 : ℂ))
    (z : P256.E.Point → ℂ) (hz : ∀ P, z P ∈ L) (hi : Function.Injective z)
    (M : Module.End ℂ V)
    (step : ∀ P, ∃ t : ℂ, t ≠ 0 ∧
      M (conicVec (z P)) = t • conicVec (z ((2 : ℕ) • P))) : False := by
  have h := iterate_step z (fun P => (2 : ℕ) • P) M step jump
  obtain ⟨a,b,c,d,hd⟩ := projected F F_bijective.1 F_zero z hi (M^jump) h
  have hne : basePoint ≠ 0 := by
    intro e
    have ho := base_order
    rw [e, addOrderOf_zero] at ho
    exact order_prime.ne_one ho.symm
  exact no_cycle L hL z hz hi F F_bijective.1 F_zero basePoint hne eight_return
    four_not_return a b c d hd

#print axioms projected
#print axioms conic_step
#print axioms no_conic_double

end CompactDualSpectrum.Direct
