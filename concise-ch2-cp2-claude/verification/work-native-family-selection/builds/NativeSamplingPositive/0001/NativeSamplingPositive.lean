import NativeSampling

/-! Positivity is checked on actual rational representatives. In particular
the cone used by common sampling cannot contain negative one. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 1200000
namespace Concise.NativeSampling
open NativeCompletedScalarAlgebra
open NativeCauchyScalars (Sequence ofSequence sequenceConstant sequenceStar sequenceMul sequenceAdd)
open NativeGaussianRational (ofRat norm)

theorem representative {x : Scalar} (h : Nonneg x) :
    ∃ f : Sequence, ofSequence f=x ∧ ∀ n, ∃ r : Rat, 0≤r ∧ f.values n=ofRat r := by
  induction h with
  | norm x =>
    obtain ⟨f,rfl⟩ := Quotient.exists_rep x
    exact ⟨sequenceMul (sequenceStar f) f,rfl,fun n =>
      ⟨norm (f.values n),NativeGaussianRational.norm_nonneg _,NativeGaussianRational.star_mul_self _⟩⟩
  | add _ _ ih ik =>
    obtain ⟨f,rfl,hf⟩ := ih
    obtain ⟨g,rfl,hg⟩ := ik
    refine ⟨sequenceAdd f g,rfl,fun n => ?_⟩
    obtain ⟨a,ha,he⟩ := hf n
    obtain ⟨b,hb,hd⟩ := hg n
    refine ⟨a+b,by grind only,?_⟩
    change f.values n+g.values n=_
    rw [he,hd,NativeGaussianRational.ofRat_add]
  | mul _ _ ih ik =>
    obtain ⟨f,rfl,hf⟩ := ih
    obtain ⟨g,rfl,hg⟩ := ik
    refine ⟨sequenceMul f g,rfl,fun n => ?_⟩
    obtain ⟨a,ha,he⟩ := hf n
    obtain ⟨b,hb,hd⟩ := hg n
    refine ⟨a*b,Rat.mul_nonneg ha hb,?_⟩
    change f.values n*g.values n=_
    rw [he,hd,NativeGaussianRational.ofRat_mul]

theorem nonneg_not_neg_one : ¬ Nonneg (-1) := by
  intro h
  obtain ⟨f,hf,hp⟩ := representative h
  have he := NativeCompletedQuadrance.separated (sequenceConstant (-1)) f (-1) 0
    (by decide) ⟨0,fun _ _ => Rat.le_refl⟩ (by
      intro n
      obtain ⟨r,hr,h⟩ := hp n
      rw [h]
      exact hr)
  exact he hf.symm

theorem nonneg_star {x : Scalar} (h : Nonneg x) : star x=x := by
  induction h with
  | norm x => rw [star_mul,star_involutive]; grind only
  | add _ _ ih ik => rw [star_add,ih,ik]
  | mul _ _ ih ik => rw [star_mul,ih,ik]

end Concise.NativeSampling
