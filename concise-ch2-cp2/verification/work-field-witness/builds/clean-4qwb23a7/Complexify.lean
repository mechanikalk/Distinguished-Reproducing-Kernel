import ClaudeField

/-!
Complexification of a Claude field whose involution is the identity.
Anisotropy makes a²+b² invertible for every nonzero pair. Norm closure in
the ground field represents each pair's norm by one square. Those two
representatives are the coordinates of a witness for norm closure here.
-/
set_option autoImplicit false
set_option genInjectivity false
namespace Concise.ClaudeModel
open Fld

structure Cplx (F : Type) where
  re : F
  im : F

namespace Cplx
variable {F : Type}

theorem ext {x y : Cplx F} (r : x.re = y.re) (s : x.im = y.im) : x = y := by
  cases x
  cases y
  cases r
  cases s
  rfl

variable [Fld F]

def ofReal (a : F) : Cplx F := ⟨a, 𝟘⟩
def i (F : Type) [Fld F] : Cplx F := ⟨𝟘, 𝟙⟩
def plus (x y : Cplx F) : Cplx F := ⟨x.re + y.re, x.im + y.im⟩
def opposite (x : Cplx F) : Cplx F := ⟨-x.re, -x.im⟩
def bar (x : Cplx F) : Cplx F := ⟨x.re, -x.im⟩
def times (x y : Cplx F) : Cplx F :=
  ⟨x.re * y.re + -(x.im * y.im), x.re * y.im + x.im * y.re⟩
def norm (x : Cplx F) : F := x.re * x.re + x.im * x.im
def reciprocal (x : Cplx F) : Cplx F :=
  ⟨x.re * Fld.inv (norm x), -x.im * Fld.inv (norm x)⟩

theorem norm_eq (x : Cplx F) : times x (bar x) = ofReal (norm x) := by
  apply ext <;> dsimp only [times, bar, ofReal, norm] <;> fring

variable (real : ∀ t : F, t† = t)

theorem real_no_i (real : ∀ t : F, t† = t) (x : F) : x * x ≠ -𝟙 := by
  intro h
  have z : x * x† + 𝟙 * (𝟙 : F)† = 𝟘 := by
    rw [real, real, mul1, h, neg_add]
  exact Fld.one_ne_zero (Fld.aniso x 𝟙 z).2

include real in
theorem sum_zero (a b : F) (eq : a*a + b*b = 𝟘) : a = 𝟘 ∧ b = 𝟘 :=
  Fld.aniso a b (by rw [real, real]; exact eq)

include real in
theorem norm_zero (x : Cplx F) (eq : norm x = 𝟘) : x = ofReal 𝟘 :=
  let h := sum_zero real x.re x.im eq
  ext h.1 h.2

include real in
theorem mul_reciprocal (x : Cplx F) (h : x ≠ ofReal 𝟘) :
    times x (reciprocal x) = ofReal 𝟙 := by
  apply ext
  · apply Eq.trans _ (Fld.mulI (a := norm x) (fun z => h (norm_zero real x z)))
    dsimp only [times, reciprocal]
    fring [norm]
  dsimp only [times, reciprocal, ofReal]
  fring

include real in
theorem norm_as_square (x : Cplx F) : ∃ t : F, t*t = norm x := by
  obtain ⟨t, h⟩ := Fld.pyth x.re x.im
  rw [real, real, real] at h
  exact ⟨t, h⟩

include real in
theorem anisotropic (x y : Cplx F)
    (eq : plus (times x (bar x)) (times y (bar y)) = ofReal 𝟘) :
    x = ofReal 𝟘 ∧ y = ofReal 𝟘 := by
  rw [norm_eq, norm_eq] at eq
  have h : norm x + norm y = 𝟘 := congrArg re eq
  obtain ⟨a, ha⟩ := norm_as_square real x
  obtain ⟨b, hb⟩ := norm_as_square real y
  rw [← ha, ← hb] at h
  obtain ⟨a0, b0⟩ := sum_zero real a b h
  exact ⟨norm_zero real x (by rw [← ha, a0, mul_zero]),
    norm_zero real y (by rw [← hb, b0, mul_zero])⟩

include real in
theorem norm_closure (x y : Cplx F) :
    ∃ z : Cplx F, times z (bar z) = plus (times x (bar x)) (times y (bar y)) := by
  obtain ⟨a, ha⟩ := norm_as_square real x
  obtain ⟨b, hb⟩ := norm_as_square real y
  refine ⟨⟨a, b⟩, ?_⟩
  rw [norm_eq, norm_eq, norm_eq, ← ha, ← hb]
  exact ext rfl (add0 _).symm

@[implicit_reducible] def field (real : ∀ t : F, t† = t) : Fld (Cplx F) where
  zero := ofReal 𝟘
  one := ofReal 𝟙
  add := plus
  mul := times
  neg := opposite
  inv := reciprocal
  conj := bar
  add_assoc := by intros; apply ext <;> dsimp only [plus] <;> fring
  add_comm := by intros; apply ext <;> dsimp only [plus] <;> fring
  add_zero := by intros; apply ext <;> dsimp only [plus, ofReal] <;> fring
  add_neg := by intros; apply ext <;> dsimp only [plus, opposite, ofReal] <;> fring
  mul_assoc := by intros; apply ext <;> dsimp only [times] <;> fring
  mul_comm := by intros; apply ext <;> dsimp only [times] <;> fring
  mul_one := by intros; apply ext <;> dsimp only [times, ofReal] <;> fring
  mul_add := by intros; apply ext <;> dsimp only [times, plus] <;> fring
  mul_inv := mul_reciprocal real
  conj_add := by intros; apply ext <;> dsimp only [bar, plus] <;> fring
  conj_mul := by intros; apply ext <;> dsimp only [bar, times] <;> fring
  conj_conj := fun x => ext rfl (neg_neg x.im)
  one_ne_zero := fun eq => Fld.one_ne_zero (congrArg re eq)
  dec := fun x y => (Fld.dec x.re y.re).elim
    (fun r => (Fld.dec x.im y.im).elim
      (fun s => .inl (ext r s)) (fun n => .inr (fun e => n (congrArg im e))))
    (fun n => .inr (fun e => n (congrArg re e)))
  aniso := anisotropic real
  pyth := norm_closure real

theorem i_sq (real : ∀ t : F, t† = t) :
    letI := field real
    i F * i F = -𝟙 := by
  change times (i F) (i F) = opposite (ofReal 𝟙)
  apply ext <;> dsimp only [times, i, ofReal, opposite] <;> fring

theorem i_conj (real : ∀ t : F, t† = t) :
    letI := field real
    (i F)† = -i F := by
  change bar (i F) = opposite (i F)
  exact ext neg_zero.symm rfl

theorem i_conj_ne (real : ∀ t : F, t† = t) :
    letI := field real
    (i F)† ≠ i F := by
  intro h
  have p : -(𝟙 : F) = 𝟙 := congrArg im h
  exact real_no_i real 𝟙 ((mul1 _).trans p.symm)

/-- Even dropping compatibility with conjugation, there is no map into a
    field with identity involution that preserves 1, negation and products. -/
theorem no_map {G : Type} [Fld G] (real : ∀ t : F, t† = t) (ground : ∀ s : G, s† = s) :
    letI := field real
    ∀ f : Cplx F → G, f 𝟙 = 𝟙 → (∀ z, f (-z) = -f z) →
      (∀ z w, f (z * w) = f z * f w) → False := by
  letI := field real
  intro f one neg mul
  apply real_no_i ground (f (i F))
  rw [← mul, i_sq real, neg, one]

#print axioms Cplx
#print axioms norm_eq
#print axioms real_no_i
#print axioms sum_zero
#print axioms norm_zero
#print axioms mul_reciprocal
#print axioms norm_as_square
#print axioms anisotropic
#print axioms norm_closure
#print axioms field
#print axioms i_sq
#print axioms i_conj
#print axioms i_conj_ne
#print axioms no_map
end Cplx
end Concise.ClaudeModel
