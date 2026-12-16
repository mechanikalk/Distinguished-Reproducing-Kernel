import MotionEntry

/- A quadratic plane with nontrivial involution and no square root of
   minus one. We use the existing pair type and coordinate operations,
   with the multiplication for u² = −t. The base field is Pythagorean.
   The two signs of t have distinct roles in the proof. -/
set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

namespace Concise.FieldModel.Twist
open ClaudeModel ClaudeModel.Fld
open ClaudeModel.Cplx (ofReal bar opposite plus ext)

variable {F : Type} [Fld F]

def times (t : F) (x y : Cplx F) : Cplx F :=
  ⟨x.re*y.re + -(t*(x.im*y.im)), x.re*y.im + x.im*y.re⟩

def norm (t : F) (x : Cplx F) : F := x.re*x.re + t*(x.im*x.im)

def reciprocal (t : F) (x : Cplx F) : Cplx F :=
  ⟨x.re * Fld.inv (norm t x), -x.im * Fld.inv (norm t x)⟩

theorem norm_eq (t : F) (x : Cplx F) : times t x (bar x) = ofReal (norm t x) := by
  apply ext <;> dsimp only [times, bar, ofReal, norm] <;> fring

/- If b ≠ 0, the vanishing equation forces (a/b)² = −t. -/
theorem norm_zero {t : F} (ns : ∀ y : F, y*y ≠ -t) (x : Cplx F)
    (h : norm t x = 𝟘) : x = ofReal 𝟘 := by
  unfold norm at h
  rcases Fld.dec x.im 𝟘 with z|nz
  · rw [z,mul_zero,mul_zero,add0] at h
    exact ext ((Fld.dec x.re 𝟘).resolve_right (fun n => mul_ne n n h)) z
  have eq : x.re*x.re = -(t*(x.im*x.im)) := neg_unique ((addC _ _).trans h)
  apply False.elim
  apply ns (x.re * Fld.inv x.im)
  apply mul_cancel (mul_ne nz nz)
  calc
    _ = (x.re*x.re)*((x.im*Fld.inv x.im)*(x.im*Fld.inv x.im)) := by fring
    _ = _ := by rw [mulI nz,mul1,mul1,eq,mul_neg,mulC (x.im*x.im)]

theorem mul_reciprocal {t : F} (ns : ∀ y : F, y*y ≠ -t) (x : Cplx F)
    (h : x ≠ ofReal 𝟘) : times t x (reciprocal t x) = ofReal 𝟙 := by
  apply ext
  · apply Eq.trans _ (Fld.mulI (a := norm t x) (fun z => h (norm_zero ns x z)))
    dsimp only [times, reciprocal]
    fring [norm]
  dsimp only [times, reciprocal, ofReal]
  fring

/- Combine real coordinates and imaginary coordinates separately before
   testing anisotropy. No square root of a general norm is needed. -/
theorem combine (real : ∀ a : F, a† = a) (t : F) (x y : Cplx F) :
    ∃ a b : F, a*a = x.re*x.re + y.re*y.re ∧ b*b = x.im*x.im + y.im*y.im ∧
      norm t ⟨a,b⟩ = norm t x + norm t y := by
  obtain ⟨a,ha⟩ := Cplx.norm_as_square real ⟨x.re,y.re⟩
  obtain ⟨b,hb⟩ := Cplx.norm_as_square real ⟨x.im,y.im⟩
  refine ⟨a,b,ha,hb,?_⟩
  change a*a + t*(b*b) = _
  rw [ha,hb]
  dsimp only [norm, Cplx.norm]
  fring

theorem anisotropic (real : ∀ a : F, a† = a) {t : F} (ns : ∀ y : F, y*y ≠ -t)
    (x y : Cplx F) (eq : plus (times t x (bar x)) (times t y (bar y)) = ofReal 𝟘) :
    x = ofReal 𝟘 ∧ y = ofReal 𝟘 := by
  rw [norm_eq, norm_eq] at eq
  have h : norm t x + norm t y = 𝟘 := congrArg Cplx.re eq
  obtain ⟨a,b,ha,hb,k⟩ := combine real t x y
  have z := norm_zero ns ⟨a,b⟩ (k.trans h)
  have za : a = 𝟘 := congrArg Cplx.re z
  have zb : b = 𝟘 := congrArg Cplx.im z
  rw [za,mul_zero] at ha
  rw [zb,mul_zero] at hb
  obtain ⟨xr,yr⟩ := Cplx.sum_zero real x.re y.re ha.symm
  obtain ⟨xi,yi⟩ := Cplx.sum_zero real x.im y.im hb.symm
  exact ⟨ext xr xi,ext yr yi⟩

theorem norm_closure (real : ∀ a : F, a† = a) (t : F) (x y : Cplx F) :
    ∃ z, times t z (bar z) = plus (times t x (bar x)) (times t y (bar y)) := by
  obtain ⟨a,b,_,_,k⟩ := combine real t x y
  refine ⟨⟨a,b⟩,?_⟩
  rw [norm_eq,norm_eq,norm_eq,k]
  exact ext rfl (add0 _).symm

@[implicit_reducible] def field (real : ∀ a : F, a† = a) (t : F)
    (ns : ∀ y : F, y*y ≠ -t) : Fld (Cplx F) where
  zero := ofReal 𝟘
  one := ofReal 𝟙
  add := plus
  mul := times t
  neg := opposite
  inv := reciprocal t
  conj := bar
  add_assoc := by intros; apply ext <;> dsimp only [plus] <;> fring
  add_comm := by intros; apply ext <;> dsimp only [plus] <;> fring
  add_zero := by intros; apply ext <;> dsimp only [plus, ofReal] <;> fring
  add_neg := by intros; apply ext <;> dsimp only [plus, opposite, ofReal] <;> fring
  mul_assoc := by intros; apply ext <;> dsimp only [times] <;> fring
  mul_comm := by intros; apply ext <;> dsimp only [times] <;> fring
  mul_one := by intros; apply ext <;> dsimp only [times, ofReal] <;> fring
  mul_add := by intros; apply ext <;> dsimp only [times, plus] <;> fring
  mul_inv := mul_reciprocal ns
  conj_add := by intros; apply ext <;> dsimp only [bar, plus] <;> fring
  conj_mul := by intros; apply ext <;> dsimp only [bar, times] <;> fring
  conj_conj := fun x => ext rfl (neg_neg x.im)
  one_ne_zero := fun eq => Fld.one_ne_zero (congrArg Cplx.re eq)
  dec := fun x y => (Fld.dec x.re y.re).elim
    (fun r => (Fld.dec x.im y.im).elim
      (fun s => .inl (ext r s)) (fun n => .inr (fun e => n (congrArg Cplx.im e))))
    (fun n => .inr (fun e => n (congrArg Cplx.re e)))
  aniso := anisotropic real ns
  pyth := norm_closure real t

/- The other sign of t excludes even a bare square root of minus one.
   The cross coordinate forces one factor to vanish. With zero constant
   coordinate the equation would give (t b)² = t. -/
theorem no_root (real : ∀ a : F, a† = a) {t : F} (gap : ∀ y : F, y*y ≠ t)
    (x : Cplx F) : times t x x ≠ opposite (ofReal 𝟙) := by
  intro h
  have a : x.re*x.re + -(t*(x.im*x.im)) = -𝟙 := congrArg Cplx.re h
  have b : x.re*x.im + x.im*x.re = -𝟘 := congrArg Cplx.im h
  rw [neg_zero] at b
  rcases Fld.dec x.im 𝟘 with z|nz
  · rw [z,mul_zero,mul_zero,neg_zero,add0] at a
    exact Cplx.real_no_i real x.re a
  have two : (𝟙 : F) + 𝟙 ≠ 𝟘 := fun e => one_ne_neg_one (neg_unique e)
  have z : x.re = 𝟘 := by
    apply mul_cancel (mul_ne two nz)
    rw [mul_zero]
    exact Eq.trans (by fring) b
  rw [z,mul_zero,zero_add] at a
  apply gap (t*x.im)
  calc
    _ = t*(t*(x.im*x.im)) := by fring
    _ = t := by rw [neg_inj a,mul1]

theorem build (real : ∀ a : F, a† = a) (t : F)
    (ns : ∀ y : F, y*y ≠ -t) (gap : ∀ y : F, y*y ≠ t) :
    ∃ (D : Type) (_ : Fld D), (∃ x : D, x† ≠ x) ∧ ∀ c : D, c*c ≠ -𝟙 := by
  letI := field real t ns
  refine ⟨Cplx F,field real t ns,⟨Cplx.i F,?_⟩,no_root real gap⟩
  intro eq
  exact one_ne_neg_one (congrArg Cplx.im eq.symm)

theorem exists_twist :
    ∃ (D : Type) (_ : Fld D), (∃ x : D, x† ≠ x) ∧ ∀ c : D, c*c ≠ -𝟙 := by
  obtain ⟨t,ht⟩ := Fld.pyth 𝟙 (𝟙 : Ground)
  change t*t = 𝟙*𝟙 + 𝟙*𝟙 at ht
  rw [mul1] at ht
  apply build fixed t
  · intro y sq
    apply no_fourth y
    rw [sq,neg_mul,mul_neg,neg_neg]
    exact ht
  intro y sq
  apply no_fourth y
  rw [sq]
  exact ht

#print axioms times
#print axioms norm
#print axioms reciprocal
#print axioms norm_eq
#print axioms norm_zero
#print axioms mul_reciprocal
#print axioms combine
#print axioms anisotropic
#print axioms norm_closure
#print axioms field
#print axioms no_root
#print axioms build
#print axioms exists_twist
end Concise.FieldModel.Twist
