import NativeCubicObstruction
import NativeQuaternionObstruction
import NativeOctonionExclusion

/-! A certificate for the even quadratic coefficient. It is checked with
natural arithmetic only. The radii are data, and all checked weights must
work for arbitrary sample moments. -/
set_option genInjectivity false
set_option maxHeartbeats 2300000
namespace Concise.NativeCubicCertificate

abbrev Radii := Nat × Nat × Nat
abbrev Weights := Nat × Nat × Nat × Nat
def check (r : Radii) (w : Weights) : Bool :=
  let (x,y,z) := r
  let (a,b,c,n) := w
  decide (n≠0 ∧
    a*x^2 + c*z^2 = n + b*y^2 ∧
    a*x^4 + c*z^4 = b*y^4 ∧
    a*x^6 + c*z^6 = b*y^6)

def standard : Radii := (1,2,3)
def primitive : Weights := (270,27,2,180)

theorem accepts : check standard primitive=true := by decide
theorem rejects_changed : check standard (270,28,2,180)=false := by decide
theorem rejects_null (r : Radii) : check r (0,0,0,0)=false := by simp [check]

/-- Solve all three moment constraints jointly. With the sign of the
middle coefficient represented separately, the smallest integral solution
is forced and every solution is a positive multiple. -/
theorem standard_iff (a b c n : Nat) :
    check standard (a,b,c,n)=true ↔
    ∃ k : Nat, 0<k ∧ a=270*k ∧ b=27*k ∧ c=2*k ∧ n=180*k := by
  change decide (n≠0 ∧ a*1+c*9=n+b*4 ∧ a*1+c*81=b*16 ∧ a*1+c*729=b*64)=true ↔ _
  rw [decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨c/2,by omega⟩
  · rintro ⟨k,h⟩
    omega

theorem minimal (w : Weights) (h : check standard w=true) :
    180≤w.2.2.2 ∧ (w.2.2.2=180 ↔ w=primitive) := by
  obtain ⟨a,b,c,n⟩ := w
  obtain ⟨k,hk,ha,hb,hc,hn⟩ := (standard_iff a b c n).mp h
  change 180≤n ∧ (n=180 ↔ (a,b,c,n)=(270,27,2,180))
  simp only [Prod.mk.injEq]
  omega

noncomputable section
open NativeSampling NativeCompletedScalarAlgebra
open NativeCubicObstruction (diagonal marker target even even_diagonal)
universe u
variable {Ω : Type u}

def combine (r : Radii) (w : Weights) (d : Scalar → Scalar) : Scalar :=
  (w.1 : Scalar)*even d r.1 - (w.2.1 : Scalar)*even d r.2.1 +
    (w.2.2.1 : Scalar)*even d r.2.2

theorem moments (r : Radii) (w : Weights) (h : check r w=true) :
    let (x,y,z) := r
    let (a,b,c,n) := w
    (a : Scalar)*(x : Scalar)^2-(b : Scalar)*(y : Scalar)^2+(c : Scalar)*(z : Scalar)^2=n ∧
    (a : Scalar)*(x : Scalar)^4-(b : Scalar)*(y : Scalar)^4+(c : Scalar)*(z : Scalar)^4=0 ∧
    (a : Scalar)*(x : Scalar)^6-(b : Scalar)*(y : Scalar)^6+(c : Scalar)*(z : Scalar)^6=0 := by
  unfold check at h
  dsimp only at h ⊢
  obtain ⟨_,ha,hb,hc⟩ := of_decide_eq_true h
  have h₂ := congrArg (fun k : Nat => (k : Scalar)) ha
  have h₄ := congrArg (fun k : Nat => (k : Scalar)) hb
  have h₆ := congrArg (fun k : Nat => (k : Scalar)) hc
  simp only [Lean.Grind.Semiring.natCast_add,Lean.Grind.Semiring.natCast_mul,
    Lean.Grind.Semiring.natCast_pow] at h₂ h₄ h₆
  exact ⟨by grind only,by grind only,by grind only⟩

theorem quadratic (r : Radii) (w : Weights) (h : check r w=true) (a b c : Scalar) :
    combine r w (diagonal a b c)=(w.2.2.2 : Scalar)*(6*a^2*b+24*a*c^2) := by
  obtain ⟨h₂,h₄,h₆⟩ := moments _ _ h
  simp only [combine,even_diagonal]
  generalize 6*a^2*b+24*a*c^2=d
  generalize 6*a*b^2+24*b*c^2=e
  generalize 2*b^3=f
  grind only

theorem combine_target (r : Radii) (w : Weights) (h : check r w=true) :
    combine r w target=6*(w.2.2.2 : Scalar) := by
  have he : target=diagonal 1 1 0 := by
    funext t
    unfold target diagonal
    grind only
  rw [he,quadratic _ _ h]
  grind only

def Listed (r : Radii) (t : Scalar) : Prop :=
  t=0 ∨ ∃ k : Nat, (k=r.1 ∨ k=r.2.1 ∨ k=r.2.2) ∧ (t=k ∨ t= -(k : Scalar))

theorem listed_real {r : Radii} {t : Scalar} (ht : Listed r t) : star t=t := by
  rcases ht with rfl|⟨k,_,rfl|rfl⟩
  · exact star_zero
  · exact NativeCauchyScalars.star_nat _
  · rw [star_neg,show star (k : Scalar)=k from NativeCauchyScalars.star_nat k]

theorem combine_eval (S : Sampling Ω) (r : Radii) (w : Weights)
    (A B C : Ω → Scalar) (hd : ∀ t, Listed r t →
      S.eval (fun x => diagonal (A x) (B x) (C x) t) (target t)) :
    S.eval (fun x => combine r w (diagonal (A x) (B x) (C x))) (combine r w target) := by
  have coeff (n : Nat) (hn : n=r.1 ∨ n=r.2.1 ∨ n=r.2.2) :
      S.eval (fun x => even (diagonal (A x) (B x) (C x)) n) (even target n) := by
    exact S.sub (S.add (hd n (.inr ⟨n,hn,.inl rfl⟩))
      (hd (-(n : Scalar)) (.inr ⟨n,hn,.inr rfl⟩))) (S.scale 2 (hd 0 (.inl rfl)))
  exact S.add (S.sub (S.scale _ (coeff r.1 (.inl rfl))) (S.scale _ (coeff r.2.1 (.inr (.inl rfl)))))
    (S.scale _ (coeff r.2.2 (.inr (.inr rfl))))

theorem checked_obstruction (r : Radii) (w : Weights) (ok : check r w=true)
    (S : Sampling Ω) (A B C : Ω → Scalar)
    (ha : ∀ x, Nonneg (A x)) (hb : ∀ x, Nonneg (B x))
    (hp : S.eval (fun x => marker (A x) (B x) (C x) 1) 1)
    (hm : S.eval (fun x => marker (A x) (B x) (C x) (-1)) 1)
    (hd : ∀ t : Scalar, Listed r t →
      S.eval (fun x => diagonal (A x) (B x) (C x) t) (target t)) : False := by
  let d : Scalar := 6*(w.2.2.2 : Scalar)
  have hz := hd 0 (.inl rfl)
  have he := S.sub (S.scale d (S.sub (S.add hp hm) (S.scale 2 hz)))
    (combine_eval S r w A B C hd)
  have ho : S.eval (fun x => d*(A x*A x*B x)) (-d) := by
    apply S.congr he
    · intro x
      rw [quadratic _ _ ok]
      unfold marker diagonal d
      grind only
    · rw [combine_target _ _ ok]
      unfold target d
      grind only
  have hn : w.2.2.2≠0 := (of_decide_eq_true ok).1
  have hne : d≠0 := fun he => ((mul_eq_zero_iff _ _).mp he).elim
    (NativeCauchyScalars.cast_nat_ne_zero (n:=6) (by decide))
    (NativeCauchyScalars.cast_nat_ne_zero hn)
  have hi := NativeCauchyScalarInverse.inverse_mul_cancel _ hne
  apply nonneg_not_neg_one
  have hneg : S.eval (fun x => A x*A x*B x) (-1) :=
    S.congr (S.scale d⁻¹ ho) (by intro; grind only) (by grind only)
  exact S.positive hneg (fun x => ((ha x).mul (ha x)).mul (hb x))

end
end Concise.NativeCubicCertificate
