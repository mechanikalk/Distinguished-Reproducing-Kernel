import OrderExtension

/-! Recover a square root from the norm and the two candidate
    squares of its first coefficient. The norm identities and
    rejection proofs hold for every nonzero radicand. -/
set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
namespace Concise.FieldModel.Ordered
open Base
variable {F : Type} [Base F]

open Quadratic (norm half recover reject_scalar norm_of_square reject_mixed)

section
variable {s : Total F} {D : Rad F}

theorem coefficients {p : Ext s D} {a b : F} (e : p*p = ⟨a,b⟩) :
    p.re*p.re + D.d*(p.im*p.im) = a ∧ p.re*p.im + p.im*p.re = b :=
  ⟨congrArg Ext.re e, congrArg Ext.im e⟩

abbrev Test (p : Ext s D) :=
  {r : Ext s D // r*r = p} ⊕ PLift (∀ r : Ext s D, r*r ≠ p)

def success {u v a b : F}
    (e : u*u + D.d*(v*v) = a ∧ u*v + v*u = b) :
    Test (Ext.mk a b : Ext s D) :=
  .inl ⟨⟨u,v⟩, coordinates e.1 e.2⟩

variable [Roots F]

def scalar (a : F) : Test (Ext.mk a 𝟘 : Ext s D) :=
  let hd : D.d ≠ 𝟘 := fun e => D.nonsquare 𝟘 ((mul_zero _).trans e.symm)
  match Roots.find a with
  | .inl ⟨u,hu⟩ =>
    success (u := u) (v := 𝟘) ⟨by rw [hu]; bring_nf, by bring_nf⟩
  | .inr nu =>
    match Roots.find (a * inv D.d) with
    | .inl ⟨v,hv⟩ =>
      success (u := 𝟘) (v := v) ⟨by
        rw [hv]
        calc
          _ = a * (D.d * inv D.d) := by bring_nf
          _ = a := by rw [mulI hd, mul1], by bring_nf⟩
    | .inr nv => .inr ⟨fun _ e =>
        reject_scalar hd (coefficients e).1 (coefficients e).2 nu.down nv.down⟩

def mixed (a b : F) (hb : b ≠ 𝟘) : Test (Ext.mk a b : Ext s D) :=
  let hd : D.d ≠ 𝟘 := fun e => D.nonsquare 𝟘 ((mul_zero _).trans e.symm)
  match Roots.find (norm D.d a b) with
  | .inr ns => .inr ⟨fun _ e => ns.down _
      (norm_of_square (coefficients e).1 (coefficients e).2)⟩
  | .inl ⟨s,hs⟩ =>
    match Roots.find (half (a+s)) with
    | .inl ⟨u,hu⟩ => success (recover hd hb hs hu)
    | .inr nu =>
      match Roots.find (half (a + -s)) with
      | .inl ⟨u,hu⟩ =>
        have ht : -s * -s = norm D.d a b := Eq.trans (by bring_nf) hs
        success (recover hd hb ht hu)
      | .inr nv => .inr ⟨fun _ e =>
          reject_mixed (coefficients e).1 (coefficients e).2 hs nu.down nv.down⟩

instance roots : Roots (Ext s D) where
  find p := if hb : p.im = 𝟘 then
      (by cases p with
          | mk a b => dsimp only at hb; subst b; exact scalar a)
    else mixed p.re p.im hb
end

#print axioms scalar
#print axioms mixed
#print axioms roots
end Concise.FieldModel.Ordered
