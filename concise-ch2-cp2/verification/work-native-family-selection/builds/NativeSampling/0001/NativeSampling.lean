import NativeJointObservation

/-! Common sampling of real components. Evaluation can be partial, as
integrability can depend on the sampled function. No dimension, support,
continuity, normalization or strict positivity is imposed on the sampler. -/
noncomputable section
set_option genInjectivity false
namespace Concise.NativeSampling
open NativeCompletedScalarAlgebra
universe u

inductive Nonneg : Scalar → Prop where
  | norm (x : Scalar) : Nonneg (star x*x)
  | add {x y : Scalar} : Nonneg x → Nonneg y → Nonneg (x+y)
  | mul {x y : Scalar} : Nonneg x → Nonneg y → Nonneg (x*y)

theorem nonneg_square {x : Scalar} (h : star x=x) : Nonneg (x*x) := by
  have he := Nonneg.norm x
  rw [h] at he
  exact he

theorem nonneg_zero : Nonneg 0 := by
  have h := Nonneg.norm 0
  rwa [show star 0*0=(0 : Scalar) by grind] at h

theorem nonneg_one : Nonneg 1 := by
  have h := Nonneg.norm 1
  rwa [star_one,show (1 : Scalar)*1=1 by grind] at h

structure Sampling (Ω : Type u) where
  eval : (Ω → Scalar) → Scalar → Prop
  unique : ∀ {f a b}, eval f a → eval f b → a=b
  add : ∀ {f g a b}, eval f a → eval g b → eval (fun x => f x + g x) (a+b)
  scale : ∀ (c : Scalar) {f a}, eval f a → eval (fun x => c*f x) (c*a)
  positive : ∀ {f a}, eval f a → (∀ x, Nonneg (f x)) → Nonneg a

variable {Ω : Type u}
theorem Sampling.sub (S : Sampling Ω) {f g : Ω → Scalar} {a b : Scalar}
    (hf : S.eval f a) (hg : S.eval g b) :
    S.eval (fun x => f x-g x) (a-b) := by
  have h := S.add hf (S.scale (-1) hg)
  rw [show (fun x => f x+ -1*g x)=(fun x => f x-g x) by funext x; grind,
    show a+ -1*b=a-b by grind] at h
  exact h

theorem Sampling.congr (S : Sampling Ω) {f g : Ω → Scalar} {a b : Scalar}
    (hf : S.eval f a) (h : ∀ x, f x=g x) (he : a=b) : S.eval g b :=
  he ▸ (funext h ▸ hf)

end Concise.NativeSampling
