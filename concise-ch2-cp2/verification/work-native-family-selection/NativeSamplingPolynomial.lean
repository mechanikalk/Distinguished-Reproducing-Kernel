import NativeSampling

/-! Algebraic interpolation inside the graph of a partial common sampler.
An optional argument combines the sampled values with their proposed
return value. The only operations on evaluations are finite differences,
addition and scalar multiplication. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 1600000
namespace Concise.NativeSampling
open NativeCompletedScalarAlgebra
universe u
variable {Ω : Type u}

def Valid (S : Sampling Ω) (v : Option Ω → Scalar) :=
  S.eval (fun x => v (some x)) (v none)

theorem Valid.scale {S : Sampling Ω} {v : Option Ω → Scalar}
    (h : Valid S v) (c : Scalar) : Valid S (fun i => c*v i) := S.scale c h

theorem Valid.add {S : Sampling Ω} {v w : Option Ω → Scalar}
    (h : Valid S v) (k : Valid S w) : Valid S (fun i => v i+w i) := S.add h k

theorem Valid.remove {S : Sampling Ω} {v w q : Option Ω → Scalar} {c : Scalar}
    (h : Valid S v) (k : Valid S w) (hc : c≠0)
    (he : ∀ i, v i = w i + c*q i) : Valid S q := by
  have inv := NativeCauchyScalarInverse.inverse_mul_cancel c hc
  have hr : ∀ i, c⁻¹*(v i-w i)=q i := by
    intro i
    rw [he]
    grind only
  exact S.congr (S.scale c⁻¹ (S.sub h k)) (fun x => hr (some x)) (hr none)

/-- Divided differences of order n+1 vanish. -/
def Degree {ι : Type u} : Nat → (Scalar → ι → Scalar) → Prop
  | 0, f => ∀ s t, f s=f t
  | n+1, f => ∀ s, ∃ g, Degree n g ∧ ∀ t i, f t i=f s i+(t-s)*g t i

theorem degree_affine {ι : Type u} (n : Nat) (a b c : ι → Scalar) {f : Scalar → ι → Scalar}
    (hf : Degree n f) :
    Degree (n+1) (fun t i => c i+(a i+t*b i)*f t i) := by
  induction n generalizing f c with
  | zero =>
    intro s
    refine ⟨fun _ i => b i*f s i,fun _ _ => rfl,?_⟩
    intro t i
    dsimp only
    rw [hf t s]
    grind only
  | succ n ih =>
    intro s
    obtain ⟨g,hg,he⟩ := hf s
    refine ⟨_,ih (fun i => b i*f s i) hg,?_⟩
    intro t i
    dsimp only
    rw [he t i]
    grind only

theorem nat_distinct {n m : Nat} (h : m<n) : (n : Scalar) - (m : Scalar) ≠ 0 := by
  intro he
  have ht : (n : Scalar)=(m : Scalar) := by grind only
  have hc := NativeCauchyScalars.embed_injective ht
  have eq : n=m := Rat.natCast_inj.mp (congrArg NativeGaussianRational.Scalar.re hc)
  omega

/-- Any run of n+1 consecutive natural evaluations suffices. -/
theorem interpolate (S : Sampling Ω) (n m : Nat) {f : Scalar → Option Ω → Scalar}
    (hd : Degree n f) (h : ∀ k : Nat, m≤k → k≤m+n → Valid S (f k))
    (t : Scalar) : Valid S (f t) := by
  induction n generalizing m f with
  | zero =>
    rw [hd t (m : Scalar)]
    exact h m (by omega) (by omega)
  | succ n ih =>
    have hm := h m (by omega) (by omega)
    obtain ⟨g,hg,he⟩ := hd (m : Scalar)
    have hr : Valid S (g t) := by
      apply ih (m+1) hg
      intro k hk hu
      exact (h k (by omega) (by omega)).remove hm (nat_distinct (by omega : m<k)) (he k)
    rw [show f t=(fun i => f m i + (t-(m : Scalar))*g t i) from funext (he t)]
    exact hm.add (hr.scale _)

def quotientPower (a b c : Scalar) : Nat → Scalar → Scalar
  | 0, _ => 0
  | n+1, t => a^n*b*c+(a+t*b)*quotientPower a b c n t

theorem quotient_degree {ι : Type u} (a b c : ι → Scalar) (p : Nat) :
    Degree p (fun t i => quotientPower (a i) (b i) (c i) p t) := by
  induction p with
  | zero => exact fun _ _ => rfl
  | succ n ih => exact degree_affine n a b (fun i => (a i)^n*b i*c i) ih

theorem power_difference (a b c t : Scalar) (p : Nat) :
    (a+t*b)^p*c=a^p*c+t*quotientPower a b c p t := by
  induction p with
  | zero => simp only [quotientPower]; grind only
  | succ n ih =>
    rw [quotientPower,Lean.Grind.Semiring.pow_succ,Lean.Grind.Semiring.pow_succ]
    grind only

theorem quotient_origin (a b c : Scalar) (n : Nat) :
    quotientPower a b c (n+1) 0=((n+1 : Nat) : Scalar)*a^n*b*c := by
  induction n with
  | zero =>
    rw [quotientPower,quotientPower]
    change _=1*a^0*b*c
    grind only
  | succ n ih =>
    rw [quotientPower,ih,Lean.Grind.Semiring.pow_succ]
    have h : ((n+1+1 : Nat) : Scalar)=((n+1 : Nat) : Scalar)+1 :=
      NativeCauchyScalars.natValue_succ (n+1)
    grind only

theorem power_coefficient (S : Sampling Ω) (a b c : Option Ω → Scalar) (n : Nat)
    (h : ∀ t : Scalar, star t=t → Valid S (fun i => (a i+t*b i)^(n+1)*c i)) :
    Valid S (fun i => (a i)^n*b i*c i) := by
  let f := fun t i => quotientPower (a i) (b i) (c i) (n+1) t
  have hz : Valid S (fun i => (a i)^(n+1)*c i) := by
    have h0 := h 0 star_zero
    simp only [show ∀ b : Scalar, (0 : Scalar)*b=0 by intro; grind only,
      show ∀ a : Scalar, a+0=a by intro; grind only] at h0
    exact h0
  have he : Valid S (f 0) := by
    apply interpolate S (n+1) 1 (quotient_degree a b c _)
    intro k hk _
    exact (h k (NativeCauchyScalars.star_nat k)).remove hz
      (NativeCauchyScalars.cast_nat_ne_zero (by omega : k≠0))
      (fun i => power_difference _ _ _ _ _)
  let d : Scalar := ((n+1 : Nat) : Scalar)
  have hc : d⁻¹*d=1 := NativeCauchyScalarInverse.inverse_mul_cancel d
    (NativeCauchyScalars.cast_nat_ne_zero (Nat.succ_ne_zero n))
  have hh (i : Option Ω) : d⁻¹*f 0 i=(a i)^n*b i*c i := by
    unfold f
    rw [quotient_origin]
    unfold d at *
    grind only
  exact S.congr (S.scale d⁻¹ he) (fun x => hh (some x)) (hh none)

end Concise.NativeSampling
