import Mathlib.GroupTheory.Coset.Defs
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Tactic.Group
import Mathlib.Data.Complex.Basic
import SelbergZeta.CharacterEigenfunction

/-!
A finite Hecke correspondence constructed from actual right cosets in H a H.
Its value is independent of representatives, and right multiplication by H
permutes its summands, proving automorphy. Finiteness of this double-coset
fiber is an explicit hypothesis. Arithmetic trace evaluations, class-number
identities and the paper's estimates are not asserted here.
-/

noncomputable section

open scoped BigOperators

namespace SelbergZeta

variable {G X : Type*} [Group G]

def rightCosetTranslate (H : Subgroup G) (g : G) :
    Quotient (QuotientGroup.rightRel H) ≃ Quotient (QuotientGroup.rightRel H) :=
  Quotient.congr (Equiv.mulRight g) (by
    intro a b
    simp only [QuotientGroup.rightRel_apply, Equiv.coe_mulRight, mul_inv_rev]
    simp only [mul_assoc, mul_inv_cancel_left])

theorem rightCosetTranslate_mk (H : Subgroup G) (g a : G) :
    rightCosetTranslate H g (Quotient.mk _ a) = Quotient.mk _ (a * g) := rfl

/-- The right cosets H a h, for h in H, in the double coset H a H. -/
def HeckeClass (H : Subgroup G) (a : G) :=
  {q : Quotient (QuotientGroup.rightRel H) // ∃ h : H, q = Quotient.mk _ (a * h)}

theorem heckeClass_membership (H : Subgroup G) (a g : G) :
    (∃ h : H, Quotient.mk (QuotientGroup.rightRel H) g = Quotient.mk _ (a * h)) ↔
      g ∈ DoubleCoset.doubleCoset a (H : Set G) H := by
  constructor
  · rintro ⟨h, hh⟩
    obtain ⟨k, hk⟩ := Quotient.exact hh
    exact DoubleCoset.mem_doubleCoset.mpr ⟨k, k.2, h, h.2, by
      change (k : G) * (a * h) = g at hk
      rw [hk.symm, mul_assoc]⟩
  · intro hg
    obtain ⟨k, hk, h, hh, heq⟩ := DoubleCoset.mem_doubleCoset.mp hg
    refine ⟨⟨h, hh⟩, Quotient.sound ⟨⟨k, hk⟩, ?_⟩⟩
    change k * (a * h) = g
    rw [heq, mul_assoc]

def heckeClassTranslate (H : Subgroup G) (a : G) (h : H) :
    HeckeClass H a ≃ HeckeClass H a :=
  (rightCosetTranslate H h).subtypeEquiv (by
    intro q
    constructor
    · rintro ⟨k, rfl⟩
      refine ⟨k * h, ?_⟩
      simp only [rightCosetTranslate_mk, Subgroup.coe_mul, mul_assoc]
    · rintro ⟨k, hk⟩
      refine ⟨k * h⁻¹, (rightCosetTranslate H h).injective ?_⟩
      rw [hk, rightCosetTranslate_mk]
      congr 1
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, inv_mul_cancel, mul_one])

variable [MulAction G X]

/-- Evaluation on a coset is well-defined because the function is H-invariant. -/
def cosetEvaluation (H : Subgroup G) (f : X → ℂ)
    (hf : ∀ (h : H) (x : X), f ((h : G) • x) = f x)
    (q : Quotient (QuotientGroup.rightRel H)) (x : X) : ℂ :=
  Quotient.lift (fun g : G ↦ f (g • x)) (by
    intro a b hab
    obtain ⟨h, hh⟩ := hab
    change (h : G) * b = a at hh
    change f (a • x) = f (b • x)
    rw [← hh, mul_smul]
    exact hf h _) q

theorem cosetEvaluation_translate (H : Subgroup G) (f : X → ℂ)
    (hf : ∀ (h : H) (x : X), f ((h : G) • x) = f x)
    (q : Quotient (QuotientGroup.rightRel H)) (g : G) (x : X) :
    cosetEvaluation H f hf q (g • x) =
      cosetEvaluation H f hf (rightCosetTranslate H g q) x := by
  induction q using Quotient.inductionOn with | h a =>
    exact congrArg f (mul_smul a g x).symm

theorem cosetEvaluation_eq_out (H : Subgroup G) (f : X → ℂ)
    (hf : ∀ (h : H) (x : X), f ((h : G) • x) = f x)
    (q : Quotient (QuotientGroup.rightRel H)) (x : X) :
    cosetEvaluation H f hf q x = f (q.out • x) :=
  (congrArg (fun r ↦ cosetEvaluation H f hf r x) (Quotient.out_eq q)).symm

/-- A finite double-coset sum, with no choice of representatives in its definition. -/
def heckeOperator (H : Subgroup G) (a : G) [Fintype (HeckeClass H a)]
    (f : X → ℂ) (hf : ∀ (h : H) (x : X), f ((h : G) • x) = f x) (x : X) : ℂ :=
  ∑ q : HeckeClass H a, cosetEvaluation H f hf q.1 x

theorem heckeOperator_invariant (H : Subgroup G) (a : G) [Fintype (HeckeClass H a)]
    (f : X → ℂ) (hf : ∀ (h : H) (x : X), f ((h : G) • x) = f x)
    (h : H) (x : X) : heckeOperator H a f hf ((h : G) • x) = heckeOperator H a f hf x := by
  unfold heckeOperator
  simp_rw [cosetEvaluation_translate]
  exact (heckeClassTranslate H a h).sum_comp (fun q ↦ cosetEvaluation H f hf q.1 x)

theorem invariantOperator_preserves_automorphy (H : Subgroup G)
    (T : (X → ℂ) →ₗ[ℂ] (X → ℂ)) (hT : IsInvariantOperator (G := G) T)
    (f : X → ℂ) (hf : ∀ (h : H) (x : X), f ((h : G) • x) = f x) :
    ∀ (h : H) (x : X), T f ((h : G) • x) = T f x := by
  intro h x
  rw [← hT h f x, funext (hf h)]

/-- Finite Hecke correspondences commute with every invariant linear operator. -/
theorem heckeOperator_commutes (H : Subgroup G) (a : G) [Fintype (HeckeClass H a)]
    (T : (X → ℂ) →ₗ[ℂ] (X → ℂ)) (hT : IsInvariantOperator (G := G) T)
    (f : X → ℂ) (hf : ∀ (h : H) (x : X), f ((h : G) • x) = f x) :
    T (heckeOperator H a f hf) = heckeOperator H a (T f)
      (invariantOperator_preserves_automorphy H T hT f hf) := by
  classical
  have heq : heckeOperator H a f hf =
      ∑ q : HeckeClass H a, fun x ↦ f (q.1.out • x) := by
    ext x
    simp only [heckeOperator, Finset.sum_apply, cosetEvaluation_eq_out]
  rw [heq, map_sum]
  ext x
  simp only [Finset.sum_apply, heckeOperator, cosetEvaluation_eq_out]
  apply Finset.sum_congr rfl
  intro q _
  exact hT q.1.out f x

end SelbergZeta
