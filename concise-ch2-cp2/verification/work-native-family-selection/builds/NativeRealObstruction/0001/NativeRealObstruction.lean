import NativeSamplingPolynomial

/-! Real homogeneous powers in any degree at least two. Two independently
variable probes force incompatible values for the same mixed moment. No
positivity, extension of integration, limit, or interchange of a derivative
and an integral is used. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 1800000
namespace Concise.NativeRealObstruction
open NativeSampling
open NativeCompletedScalarAlgebra
universe u
variable {Ω : Type u}

def paired (f : Ω → Scalar) (v : Scalar) : Option Ω → Scalar
  | some x => f x
  | none => v

theorem first (S : Sampling Ω) (n : Nat) (a b c : Ω → Scalar) (v : Scalar)
    (h : ∀ s : Scalar, star s=s →
      S.eval (fun x => (a x+s*b x)^(n+1)*c x) ((1+s*v)^(n+1))) :
    S.eval (fun x => (a x)^n*b x*c x) v := by
  have hh : ∀ s : Scalar, star s=s → Valid S (fun i =>
      (paired a 1 i+s*paired b v i)^(n+1)*paired c 1 i) := by
    intro s hs
    exact S.congr (h s hs) (fun _ => rfl) (by simp only [paired]; grind only)
  have hd := power_coefficient S _ _ _ _ hh
  exact S.congr hd (fun _ => rfl) (by simp only [paired,Lean.Grind.Semiring.one_pow]; grind only)

theorem zero_first (S : Sampling Ω) (n : Nat) (a b c : Ω → Scalar)
    (h : ∀ s : Scalar, star s=s → S.eval (fun x => (a x+s*b x)^(n+1)*c x) 0) :
    S.eval (fun x => (a x)^n*b x*c x) 0 := by
  have hh : ∀ s : Scalar, star s=s → Valid S (fun i =>
      (paired a 1 i+s*paired b 0 i)^(n+1)*paired c 0 i) := by
    intro s hs
    exact S.congr (h s hs) (fun _ => rfl) (by simp only [paired]; grind only)
  have hd := power_coefficient S _ _ _ _ hh
  exact S.congr hd (fun _ => rfl) (by simp only [paired]; grind only)

theorem linear_coefficient (S : Sampling Ω) (n : Nat) (a b c : Ω → Scalar)
    (h : ∀ s : Scalar, star s=s → S.eval (fun x => (a x+s*b x)^(n+1)*c x) s) :
    S.eval (fun x => ((n+1 : Nat) : Scalar)*(a x)^n*b x*c x) 1 := by
  let f := fun t => paired (fun x => quotientPower (a x) (b x) (c x) (n+1) t) 1
  have hd : Degree (n+1) f := by
    have hp := quotient_degree (paired a 0) (paired b 0) (paired c 0) (n+1)
    obtain ⟨_,_,_⟩ := hp 0
    intro s
    obtain ⟨g,hg,he⟩ := quotient_degree (paired a 0) (paired b 0) (paired c 0) (n+1) s
    refine ⟨g,hg,?_⟩
    intro t i
    cases i with
    | some x => exact he t (some x)
    | none =>
      have hh := he t none
      simp only [paired,quotientPower] at hh
      change (1 : Scalar)=1+(t-s)*g t none
      grind only
  have hz : S.eval (fun x => (a x)^(n+1)*c x) 0 :=
    S.congr (h 0 star_zero) (by intro; grind only) rfl
  have he : Valid S (f 0) := by
    apply interpolate S (n+1) 1 hd
    intro k hk _
    have hk' := NativeCauchyScalars.cast_nat_ne_zero (by omega : k≠0)
    have hi := NativeCauchyScalarInverse.inverse_mul_cancel _ hk'
    apply S.congr (S.scale (k : Scalar)⁻¹ (S.sub (h k (NativeCauchyScalars.star_nat k)) hz))
    · intro x
      simp only [f,paired]
      rw [power_difference]
      grind only
    · change _=(1 : Scalar)
      grind only
  exact S.congr he (fun x => quotient_origin _ _ _ _) rfl

theorem no_power (S : Sampling Ω) (p : Nat) (hp : 2 ≤ p) (a b : Ω → Scalar)
    (h : ∀ s t : Scalar, star s=s → star t=t →
      S.eval (fun x => (a x+s*b x)^p*(a x+t*b x)^p) ((1+s*t)^p)) : False := by
  obtain ⟨n,rfl⟩ : ∃ n, p=n+1+1 := ⟨p-2,by omega⟩
  have h1 (t : Scalar) (ht : star t=t) :
      S.eval (fun x => (a x+t*b x)^(n+1+1)*((a x)^(n+1)*b x)) t :=
    S.congr (first S (n+1) a b (fun x => (a x+t*b x)^(n+1+1)) t
      (fun s hs => h s t hs ht)) (by intro; grind only) rfl
  have h2 (t : Scalar) (ht : star t=t) :
      S.eval (fun x => (a x+t*b x)^(n+1)*(b x*(a x)^(n+1+1))) 0 := by
    have hh (s : Scalar) (hs : star s=s) :
        S.eval (fun x => ((a x+t*b x)+s*b x)^(n+1+1)*(a x)^(n+1+1)) ((1+s*0)^(n+1+1)) := by
      apply S.congr (h (t+s) 0 (by rw [star_add,ht,hs]) star_zero)
      · intro x
        rw [show a x+(t+s)*b x=a x+t*b x+s*b x by grind only,
          show a x+0*b x=a x by grind only]
      · rw [show 1+(t+s)*0=1+s*0 by grind only]
    exact S.congr (first S (n+1) _ b _ 0 hh) (by intro; grind only) rfl
  have nonzero := linear_coefficient S (n+1) a b _ h1
  have hz := zero_first S n a b _ h2
  have zero := S.scale ((n+1+1 : Nat) : Scalar) hz
  apply zero_ne_one
  apply S.unique _ nonzero
  apply S.congr zero
  · intro x
    simp only [Lean.Grind.Semiring.pow_succ]
    grind only
  · grind only

end Concise.NativeRealObstruction
