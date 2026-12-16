import NativeQuaternionPositive

/-! Reproduction for the compact Hamilton kernel. The same scalar sampling
relation reads each of the four coordinates of the ordered product.
Only the real component at two kinds of probe pairs is needed below. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 1600000
namespace Concise.NativeQuaternion
open NativeCompletedScalarAlgebra
open NativeSampling (Sampling)
universe u
variable {Ω : Type u} {m n : Nat}

def Evaluates (S : Sampling Ω) (f : Ω → Q) (q : Q) : Prop :=
  S.eval (fun x => (f x).re) q.re ∧
  S.eval (fun x => (f x).imI) q.imI ∧
  S.eval (fun x => (f x).imJ) q.imJ ∧
  S.eval (fun x => (f x).imK) q.imK

def FullReproduction (S : Sampling Ω) (sample : Ω → Vec m) : Prop :=
  (∀ ω, Real (sample ω)) ∧
  ∀ p q, Real p → Real q → Evaluates S (fun ω => product p (sample ω) q) (kernel p q)

def RealReproduction (S : Sampling Ω) (sample : Ω → Vec m) : Prop :=
  (∀ ω, Real (sample ω)) ∧
  ∀ p q, Real p → Real q → S.eval (fun ω => (product p (sample ω) q).re) (kernel p q).re

theorem FullReproduction.toReal {S : Sampling Ω} {sample : Ω → Vec m}
    (h : FullReproduction S sample) : RealReproduction S sample :=
  ⟨h.1,fun p q hp hq => (h.2 p q hp hq).1⟩

theorem cubic_tests {S : Sampling Ω} {sample : Ω → Vec (n+2)}
    (h : RealReproduction S sample) (t : Scalar) (ht : star t=t) :
    S.eval (fun x => A (sample x)*(A (sample x)+2*t*C (sample x)+t^2*B (sample x))*
      (A (sample x)+t*C (sample x))) 1 ∧
    S.eval (fun x => (A (sample x)+2*t*C (sample x)+t^2*B (sample x))^3) ((1+t^2)^3) := by
  have h₀ := e_real n 0 star_zero
  have h₁ := e_real n t ht
  exact ⟨S.congr (h.2 _ _ h₀ h₁) (fun x => marker_product (sample x) t) (marker_target n t),
    S.congr (h.2 _ _ h₁ h₁) (fun x => diagonal_product (sample x) t) (diagonal_target n t)⟩

end Concise.NativeQuaternion
