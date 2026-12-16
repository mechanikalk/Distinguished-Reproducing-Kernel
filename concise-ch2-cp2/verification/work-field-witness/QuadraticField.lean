import FieldBase

/-! Adjoin a square root of d = 1 + x² when d is not already a square.
The cone records nonnegativity of the constant coefficient and permits
a zero constant coefficient only at zero. No total order is needed. -/
set_option autoImplicit false

set_option genInjectivity false
namespace Concise.FieldModel.Quadratic
open Base
variable {F : Type} [Base F]

theorem factor_zero {a b : F} (hn : a ≠ 𝟘) (he : a * b = 𝟘) : b = 𝟘 := by
  calc
    b = (a * inv a) * b := by rw [mulI hn, one_mul]
    _ = inv a * (a * b) := by bring_nf
    _ = 𝟘 := by rw [he, mul_zero]

theorem mul_ne {a b : F} (ha : a ≠ 𝟘) (hb : b ≠ 𝟘) : a * b ≠ 𝟘 :=
  fun e => hb (factor_zero ha e)

theorem sq_zero {a : F} (e : a * a = 𝟘) : a = 𝟘 := by
  by_cases h : a = 𝟘
  · exact h
  exact factor_zero h e

theorem sub_zero {a b : F} (e : a + -b = 𝟘) : a = b :=
  add_cancel ((addC (-b) a).trans (e.trans (neg_add b).symm))

def norm (d a b : F) := a*a + -(d*(b*b))

theorem norm_ne {d a b : F} (h : ∀ r : F, r*r ≠ d) (nz : a = 𝟘 → b = 𝟘 → False) :
    norm d a b ≠ 𝟘 := by
  intro eq
  have he : a*a = d*(b*b) := sub_zero eq
  by_cases hb : b = 𝟘
  · rw [hb, mul_zero, mul_zero] at he
    exact nz (sq_zero he) hb
  apply h (a * inv b)
  calc
    a * inv b * (a * inv b) = (a*a) * (inv b * inv b) := by bring_nf
    _ = d * (b*b) * (inv b * inv b) := by rw [he]
    _ = d * (b * inv b) * (b * inv b) := by bring_nf
    _ = d := by rw [mulI hb, mul1, mul1]

structure Ext (x : F) (h : ∀ r : F, r*r ≠ 𝟙 + x*x) where
  re : F
  im : F

section
variable {x : F} {h : ∀ r : F, r*r ≠ 𝟙 + x*x}

theorem coordinates {p q : Ext x h} (a : p.re = q.re) (b : p.im = q.im) : p = q :=
  (congrArg (fun t => (Ext.mk t p.im : Ext x h)) a).trans
    (congrArg (fun t => (Ext.mk q.re t : Ext x h)) b)

def decideEq (p q : Ext x h) : Decidable (p = q) :=
  if a : p.re = q.re then
    if b : p.im = q.im then .isTrue (coordinates a b)
    else .isFalse (fun e => b (congrArg Ext.im e))
  else .isFalse (fun e => a (congrArg Ext.re e))

def plus (p q : Ext x h) : Ext x h := ⟨p.re + q.re, p.im + q.im⟩

def times (p q : Ext x h) : Ext x h :=
  ⟨p.re*q.re + (𝟙 + x*x)*(p.im*q.im), p.re*q.im + p.im*q.re⟩

def opposite (p : Ext x h) : Ext x h := ⟨-p.re, -p.im⟩

def reciprocal (p : Ext x h) : Ext x h :=
  let z := inv (norm (𝟙 + x*x) p.re p.im)
  ⟨p.re*z, -p.im*z⟩

theorem times_reciprocal (p : Ext x h) (nz : p ≠ ⟨𝟘, 𝟘⟩) :
    times p (reciprocal p) = ⟨𝟙, 𝟘⟩ := by
  have hn := norm_ne h (a := p.re) (b := p.im)
    (fun a b => nz (coordinates a b))
  apply coordinates
  · dsimp only [times, reciprocal]
    exact Eq.trans (by bring_nf [norm]) (mulI hn)
  · dsimp only [times, reciprocal]
    bring_nf

def cone (p : Ext x h) := pos p.re ∧ (p.re = 𝟘 → p.im = 𝟘)

theorem cone_square (p : Ext x h) : cone (times p p) := by
  have hr : (times p p).re = p.re*p.re + (p.im*p.im + (x*p.im)*(x*p.im)) := by
    dsimp only [times]
    bring_nf
  have hp := pos_add _ _ (pos_square p.im) (pos_square (x*p.im))
  constructor
  · rw [hr]
    exact pos_add _ _ (pos_square p.re) hp
  intro e
  rw [hr] at e
  have z := sq_zero (pos_cancel _ _ (pos_square p.re) hp e)
  change p.re*p.im + p.im*p.re = 𝟘
  rw [z]
  bring_nf

theorem cone_plus (p q : Ext x h) (hp : cone p) (hq : cone q) : cone (plus p q) := by
  refine ⟨pos_add _ _ hp.1 hq.1, ?_⟩
  intro e
  have a := hp.2 (pos_cancel _ _ hp.1 hq.1 e)
  have b := hq.2 (pos_cancel _ _ hq.1 hp.1 ((addC _ _).trans e))
  change p.im + q.im = 𝟘
  rw [a, b, add0]

theorem cone_cancel (p q : Ext x h) (hp : cone p) (hq : cone q)
    (e : plus p q = ⟨𝟘, 𝟘⟩) : p = ⟨𝟘, 𝟘⟩ := by
  have a := pos_cancel _ _ hp.1 hq.1 (congrArg Ext.re e)
  exact coordinates a (hp.2 a)

instance field : Base (Ext x h) where
  zero := ⟨𝟘, 𝟘⟩
  one := ⟨𝟙, 𝟘⟩
  add := plus
  mul := times
  neg := opposite
  inv := reciprocal
  add_assoc p q r := coordinates (addA _ _ _) (addA _ _ _)
  add_comm p q := coordinates (addC _ _) (addC _ _)
  add_zero p := coordinates (add0 _) (add0 _)
  add_neg p := coordinates (addN _) (addN _)
  mul_assoc p q r := by
    apply coordinates <;> dsimp only [times] <;> bring_nf
  mul_comm p q := by
    apply coordinates <;> dsimp only [times] <;> bring_nf
  mul_one p := by
    apply coordinates <;> dsimp only [times] <;> bring_nf
  mul_add p q r := by
    apply coordinates <;> dsimp only [times, plus] <;> bring_nf
  mul_inv := times_reciprocal
  inv_zero := by
    apply coordinates <;> dsimp only [reciprocal] <;> bring_nf
  one_ne_zero := fun e => one_ne_zero (F := F) (congrArg Ext.re e)
  dec := decideEq
  pos := cone
  pos_square := cone_square
  pos_add := cone_plus
  pos_cancel := cone_cancel
end

section
variable (x : F) (h : ∀ r : F, r*r ≠ 𝟙 + x*x)

def lift (a : F) : Ext x h := ⟨a, 𝟘⟩

theorem lift_mul (a b : F) : lift x h (a*b) = lift x h a * lift x h b := by
  change lift x h (a*b) = times (lift x h a) (lift x h b)
  apply coordinates <;> dsimp only [times, lift] <;> bring_nf

theorem lift_inv (a : F) : lift x h (inv a) = inv (lift x h a) := by
  by_cases ha : a = 𝟘
  · rw [ha, inv_zero]
    exact inv_zero.symm
  have hl : lift x h a ≠ 𝟘 := fun e => ha (congrArg Ext.re e)
  have he : lift x h a * lift x h (inv a) = 𝟙 := by
    rw [← lift_mul, mulI ha]
    rfl
  calc
    lift x h (inv a) = (lift x h a * inv (lift x h a)) * lift x h (inv a) := by
      rw [mulI hl, one_mul]
    _ = inv (lift x h a) * (lift x h a * lift x h (inv a)) := by bring_nf
    _ = inv (lift x h a) := by rw [he, mul1]

def emb : Emb F (Ext x h) where
  send := lift x h
  inj e := congrArg Ext.re e
  zero := rfl
  one := rfl
  add _ _ := coordinates rfl (add0 𝟘).symm
  mul := lift_mul x h
  neg _ := coordinates rfl neg_zero.symm
  inv := lift_inv x h

theorem adjoined : (Ext.mk 𝟘 𝟙 : Ext x h) * Ext.mk 𝟘 𝟙 = (emb x h).send (𝟙 + x*x) := by
  change times ⟨𝟘, 𝟙⟩ ⟨𝟘, 𝟙⟩ = lift x h (𝟙 + x*x)
  apply coordinates <;> dsimp only [times, lift] <;> bring_nf
end

#print axioms emb
#print axioms adjoined
#print axioms norm_ne
#print axioms times_reciprocal
#print axioms cone_square
#print axioms field
end Concise.FieldModel.Quadratic
