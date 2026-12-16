import OrderBase
import OrderLaws

/-! The coordinates and multiplication follow QuadraticField.lean.
    Here we may take any nonnegative nonsquare as the radicand.
    The sign is computed from both coefficients and the norm. -/
set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
namespace Concise.FieldModel.Ordered
open Base
variable {F : Type} [Base F]

open Quadratic (norm norm_ne)

structure Ext (s : Total F) (D : Rad F) where
  re : F
  im : F

section
variable {s : Total F} {D : Rad F}

theorem coordinates {p q : Ext s D} (a : p.re = q.re) (b : p.im = q.im) : p = q :=
  (congrArg (fun t => (Ext.mk t p.im : Ext s D)) a).trans
    (congrArg (fun t => (Ext.mk q.re t : Ext s D)) b)

def decideEq (p q : Ext s D) : Decidable (p = q) :=
  if a : p.re = q.re then
    if b : p.im = q.im then .isTrue (coordinates a b)
    else .isFalse (fun e => b (congrArg Ext.im e))
  else .isFalse (fun e => a (congrArg Ext.re e))

def plus (p q : Ext s D) : Ext s D := ⟨p.re + q.re, p.im + q.im⟩

def times (p q : Ext s D) : Ext s D :=
  ⟨p.re*q.re + D.d*(p.im*q.im), p.re*q.im + p.im*q.re⟩

def opposite (p : Ext s D) : Ext s D := ⟨-p.re, -p.im⟩

def reciprocal (p : Ext s D) : Ext s D :=
  let z := inv (norm D.d p.re p.im)
  ⟨p.re*z, -p.im*z⟩

theorem times_reciprocal (p : Ext s D) (nz : p ≠ ⟨𝟘, 𝟘⟩) :
    times p (reciprocal p) = ⟨𝟙, 𝟘⟩ := by
  have hn := norm_ne D.nonsquare (a := p.re) (b := p.im)
    (fun a b => nz (coordinates a b))
  apply coordinates
  · dsimp only [times, reciprocal]
    exact Eq.trans (by bring_nf [norm]) (mulI hn)
  · dsimp only [times, reciprocal]
    bring_nf

instance field : Base (Ext s D) where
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
  pos p := Cone D p.re p.im
  pos_square p := cone_square s D p.re p.im
  pos_add _ _ := cone_add s D
  pos_cancel _ _ hp hq eq := by
    have zero := cone_cancel s D hp hq (congrArg Ext.re eq) (congrArg Ext.im eq)
    exact coordinates zero.1 zero.2
end

section
variable (s : Total F) (D : Rad F)

def lift (a : F) : Ext s D := ⟨a, 𝟘⟩

theorem lift_mul (a b : F) : lift s D (a*b) = lift s D a * lift s D b := by
  change lift s D (a*b) = times (lift s D a) (lift s D b)
  apply coordinates <;> dsimp only [times, lift] <;> bring_nf

theorem lift_inv (a : F) : lift s D (inv a) = inv (lift s D a) := by
  by_cases ha : a = 𝟘
  · rw [ha, inv_zero]
    exact inv_zero.symm
  have hl : lift s D a ≠ 𝟘 := fun e => ha (congrArg Ext.re e)
  have he : lift s D a * lift s D (inv a) = 𝟙 := by
    rw [← lift_mul, mulI ha]
    rfl
  calc
    lift s D (inv a) = (lift s D a * inv (lift s D a)) * lift s D (inv a) := by
      rw [mulI hl, one_mul]
    _ = inv (lift s D a) * (lift s D a * lift s D (inv a)) := by bring_nf
    _ = inv (lift s D a) := by rw [he, mul1]

def emb : Emb F (Ext s D) where
  send := lift s D
  inj e := congrArg Ext.re e
  zero := rfl
  one := rfl
  add _ _ := coordinates rfl (add0 𝟘).symm
  mul := lift_mul s D
  neg _ := coordinates rfl neg_zero.symm
  inv := lift_inv s D

theorem adjoined : (Ext.mk 𝟘 𝟙 : Ext s D) * Ext.mk 𝟘 𝟙 = (emb s D).send D.d := by
  change times ⟨𝟘, 𝟙⟩ ⟨𝟘, 𝟙⟩ = lift s D D.d
  apply coordinates <;> dsimp only [times, lift] <;> bring_nf
end

def listing (s : Total F) (D : Rad F) (l : Listing F) :
    Listing (Ext s D) where
  encode p := (l.prod l).encode (p.re, p.im)
  decode n := let p := (l.prod l).decode n
              ⟨p.1,p.2⟩
  back p := congrArg (fun q : F × F => (Ext.mk q.1 q.2 : Ext s D))
    ((l.prod l).back (p.re,p.im))

/- Bound p = a+b√d above by a+1+d b² using the base field.
   The identity (1+t)²−t = 1+t+t² shows that the bound holds for both signs of b. -/
theorem ext_bounded (s : Total F) (D : Rad F) (bound : Bounded F) :
    Bounded (Ext s D) := by
  have num (n : Nat) : numeral (Ext s D) n = lift s D (numeral F n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change numeral (Ext s D) n + 𝟙 = (emb s D).send (numeral F n + 𝟙)
      rw [ih,(emb s D).add,(emb s D).one]
      rfl
  intro p
  let t := D.d * (p.im * p.im)
  obtain ⟨n,b⟩ := bound (p.re + (𝟙 + t))
  refine ⟨n,?_⟩
  rw [num]
  change Cone D (numeral F n + -p.re) (𝟘 + -p.im)
  let r := numeral F n + -p.re
  have rem : pos (r + -(𝟙+t)) := by
    rw [show r + -(𝟙+t) = numeral F n + -(p.re + (𝟙+t)) by unfold r; bring_nf]
    exact b
  have one : pos (𝟙 : F) := (mul1 (𝟙 : F)) ▸ pos_square (𝟙 : F)
  have step := pos_add _ _ one (s.mul D.nd (pos_square p.im))
  have hr : pos r := by
    exact (show r + -(𝟙+t) + (𝟙+t) = r by bring_nf) ▸ pos_add _ _ rem step
  refine .inl ⟨hr,?_⟩
  rw [show norm D.d r (𝟘 + -p.im) =
    (r + -(𝟙+t))*(r + (𝟙+t)) + (𝟙+t + t*t) by unfold t; bring_nf [norm]]
  exact pos_add _ _ (s.mul rem (pos_add _ _ hr step)) (pos_add _ _ step (pos_square t))

#print axioms ext_bounded
#print axioms times_reciprocal
#print axioms field
#print axioms emb
#print axioms adjoined
#print axioms listing
end Concise.FieldModel.Ordered
