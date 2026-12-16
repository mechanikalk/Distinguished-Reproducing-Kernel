import PolarHomRead

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.PolarHom
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast
open CycleForms PhaseGrowth
variable {F : Type} [Fld F] {a b c d k t z : F}

/-- Unit normalization from a map tested on the reference and the
    unused ray. In particular the map need not be linear. -/
theorem polar_hom_local (U : P3 F → P3 F)
    (go : U (𝟙,𝟘,𝟘)=(a,a*z,𝟘))
    (back : U (U (𝟙,𝟘,𝟘))=(k,𝟘,𝟘))
    (other : U (U (𝟘,𝟘,𝟙))=(𝟘,𝟘,k))
    (keep : ∀ x y, kk (U x) (U y)=kk x y) :
    ∃ c : F, c†=c ∧ c*c*(𝟙+z*z†)=𝟙 := by
  have unit := keep (𝟙,𝟘,𝟘) (𝟙,𝟘,𝟘)
  have first := keep (U (𝟙,𝟘,𝟘)) (𝟙,𝟘,𝟘)
  have base := keep (𝟘,𝟘,𝟙) (U (𝟙,𝟘,𝟘))
  have oblique := keep (𝟘,𝟘,𝟙) (𝟙,𝟘,𝟘)
  have last := keep (U (𝟘,𝟘,𝟙)) (𝟘,𝟘,𝟙)
  rw [back] at first base
  rw [go] at unit first base oblique
  rw [other] at last
  exact polar_hom_read _ unit first base oblique (keep _ _) last

/-- The fixed normalizing scalar gives an actual self-adjoint
    exchange. Its square fixes all representatives with no residual
    phase. Both the positive form and its cube are carried exactly. -/
theorem polar_hom_construct (fc : c†=c) (norm : c*c*(𝟙+z*z†)=𝟙) :
    let U := fun x : P3 F =>
      (c*(x.1+z†*x.2.1),c*(z*x.1 + -x.2.1),x.2.2)
    U (𝟙,𝟘,𝟘)=(c,c*z,𝟘) ∧ U (𝟙,z,𝟘)=(c*(𝟙+z*z†),𝟘,𝟘) ∧
    U (𝟘,𝟘,𝟙)=(𝟘,𝟘,𝟙) ∧
    (∀ x, U (U x)=x) ∧ (∀ x y, hh (U x) y=hh x (U y)) ∧
    (∀ x y, hh (U x) (U y)=hh x y) ∧ ∀ x y, kk (U x) (U y)=kk x y := by
  intro U
  have twice (x : P3 F) : U (U x)=x := by
    apply Prod.ext
    · calc
        _ = (c*c*(𝟙+z*z†))*x.1 := by dsimp only [U]; fring
        _ = _ := by rw [norm,one_mul]
    apply Prod.ext
    · calc
        _ = (c*c*(𝟙+z*z†))*x.2.1 := by dsimp only [U]; fring
        _ = _ := by rw [norm,one_mul]
    exact rfl
  have self (x y : P3 F) : hh (U x) y=hh x (U y) := by
    dsimp only [hh,U]
    rw [cjM c,cjM c,fc]
    fring
  have keep (x y : P3 F) : hh (U x) (U y)=hh x y := by rw [self,twice]
  refine ⟨?_,?_,?_,twice,self,keep,fun x y => congrArg cu (keep x y)⟩
  all_goals
    apply Prod.ext
    · dsimp only [U]
      fring
    apply Prod.ext
    · dsimp only [U]
      fring
    exact rfl

/-- A compact cubic isometry interchanges the rays through E and
    (1,z,0). Its square may be a common nonidentity scalar. -/
def polar_hom_exchange (z : F) :=
  ∃ (U : P3 F → P3 F) (a b k : F),
    U (𝟙,𝟘,𝟘)=(a,a*z,𝟘) ∧ U (𝟙,z,𝟘)=(b,𝟘,𝟘) ∧
    (∀ x, U (U x)=act k x) ∧ ∀ x y, kk (U x) (U y)=kk x y

theorem polar_hom_exchange_iff (z : F) :
    polar_hom_exchange z ↔ ∃ c : F, c†=c ∧ c*c*(𝟙+z*z†)=𝟙 := by
  constructor
  · rintro ⟨U,a,b,k,go,_,twice,keep⟩
    apply polar_hom_local (k:=k) U go _ _ keep
    · rw [twice] <;> dsimp only [act,sm] <;> rw [mul1,mul_zero]
    rw [twice] <;> dsimp only [act,sm] <;> rw [mul1,mul_zero]
  rintro ⟨c,fc,norm⟩
  obtain ⟨go,back,_,twice,_,_,keep⟩ := polar_hom_construct fc norm
  refine ⟨_,_,_,𝟙,go,back,?_,keep⟩
  intro x
  refine Eq.trans (twice x) ?_
  change x=(𝟙*x.1,𝟙*x.2.1,𝟙*x.2.2)
  rw [one_mul,one_mul,one_mul]

/-- The weak two-ray test can be upgraded to an exchange on the
    entire plane. A different map may carry out the exchange. -/
theorem polar_hom_two_rays (z : F) :
    polar_hom_exchange z ↔ ∃ (U : P3 F → P3 F) (a k : F),
    U (𝟙,𝟘,𝟘)=(a,a*z,𝟘) ∧ U (U (𝟙,𝟘,𝟘))=(k,𝟘,𝟘) ∧
    U (U (𝟘,𝟘,𝟙))=(𝟘,𝟘,k) ∧ ∀ x y, kk (U x) (U y)=kk x y := by
  constructor
  · rintro ⟨U,a,b,k,go,_,twice,keep⟩
    refine ⟨U,a,k,go,?_,?_,keep⟩ <;> rw [twice] <;> dsimp only [act,sm] <;> rw [mul1,mul_zero]
  rintro ⟨U,a,k,go,back,other,keep⟩
  exact (polar_hom_exchange_iff z).mpr (polar_hom_local U go back other keep)

#print axioms polar_hom_local
#print axioms polar_hom_construct
#print axioms polar_hom_exchange
#print axioms polar_hom_exchange_iff
#print axioms polar_hom_two_rays
end Concise.FieldModel.PolarHom
