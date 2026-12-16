import NativeOctonionAlgebra

/-! A single sampler for every component of the ordered product.
Its real component alone supplies both families of scalar identities. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 1800000
namespace Concise.NativeOctonion
open NativeCompletedScalarAlgebra
open NativeSampling (Sampling)
universe u
variable {Ω : Type u} (S : Sampling Ω)

def Eval (g : Ω → Horizontal) (v : Horizontal) : Prop :=
  S.eval (fun x => (g x).1) v.1 ∧ ∀ i, S.eval (fun x => (g x).2 i) (v.2 i)

theorem eval_unique {g : Ω → Horizontal} {v w : Horizontal}
    (hv : Eval S g v) (hw : Eval S g w) : v=w :=
  Prod.ext (S.unique hv.1 hw.1) (funext fun i => S.unique (hv.2 i) (hw.2 i))

variable (label : Ω → Horizontal)

def RealReproduction : Prop := ∀ p q, IsReal p → IsReal q →
  S.eval (fun x => (octMul (kernel p (label x)) (kernel (label x) q)).1) (kernel p q).1

def FullReproduction : Prop := ∀ p q, IsReal p → IsReal q →
  Eval S (fun x => octMul (kernel p (label x)) (kernel (label x) q)) (kernel p q)

theorem real_of_full (h : FullReproduction S label) : RealReproduction S label :=
  fun p q hp hq => (h p q hp hq).1

theorem cubic_tests (h : RealReproduction S label) (t : Scalar) (ht : star t=t) :
    S.eval (fun x => 1*(1+2*t*(label x).1+t^2*normSq (label x))*(1+t*(label x).1)) 1 ∧
    S.eval (fun x => (1+2*t*(label x).1+t^2*normSq (label x))^3) ((1+t^2)^3) := by
  have hr := e_real t ht
  refine ⟨S.congr (h _ _ (e_real 0 star_zero) hr) ?_ (origin_target t),
    S.congr (h _ _ hr hr) (fun x => diagonal_product (label x) t) (diagonal_target t)⟩
  intro x
  rw [origin_product]
  grind only

end Concise.NativeOctonion
