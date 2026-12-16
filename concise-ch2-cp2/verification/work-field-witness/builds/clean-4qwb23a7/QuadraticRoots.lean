import QuadraticField

/-! A decision procedure for squares over a quadratic extension.
A candidate (u,v) for a square root of (a,b) must satisfy
  u² + d v² = a,  2uv = b,  (u² - d v²)² = a² - d b².
When b ≠ 0 we compute a square root s of the last right-hand side, try
u² = (a+s)/2 and u² = (a-s)/2, and recover v by division. The case b = 0
also allows u = 0, so we test a and a/d separately. -/
set_option autoImplicit false
namespace Concise.FieldModel.Quadratic
open Base
variable {F : Type} [Base F]

theorem two_ne : (𝟙 : F) + 𝟙 ≠ 𝟘 := by
  have hp : pos ((𝟙 : F)*𝟙) := pos_square _
  rw [mul1] at hp
  exact fun e => one_ne_zero (pos_cancel _ _ hp hp e)

def half (a : F) := a * inv (𝟙 + 𝟙)

theorem double_half (a : F) : half a + half a = a := by
  calc
    half a + half a = a * ((𝟙 + 𝟙) * inv (𝟙 + 𝟙)) := by bring_nf [half]
    _ = a := by rw [mulI two_ne, mul1]

theorem half_double (a : F) : half (a + a) = a := by
  exact Eq.trans (by bring_nf [half]) (double_half a)

theorem same_square {a b : F} (e : a*a = b*b) : a = b ∨ a = -b := by
  by_cases h : a + -b = 𝟘
  · exact .inl (sub_zero h)
  have t : (a + -b) * (a + b) = 𝟘 := by
    calc
      _ = a*a + -(b*b) := by bring_nf
      _ = 𝟘 := by rw [e, addN]
  exact .inr (neg_unique ((addC _ _).trans (factor_zero h t)))

theorem norm_of_square {a b u v d : F} (hr : u*u + d*(v*v) = a) (hi : u*v + v*u = b) :
    norm d u v * norm d u v = norm d a b := by
  rw [← hr, ← hi]
  bring_nf [norm]

theorem recover {a b d s u : F} (hd : d ≠ 𝟘) (hb : b ≠ 𝟘)
    (hs : s*s = norm d a b) (hu : u*u = half (a+s)) :
    let v := b * inv (u+u)
    u*u + d*(v*v) = a ∧ u*v + v*u = b := by
  have hw : (u+u)*u = a+s := by
    rw [add_mul, hu, double_half]
  have ht : (u+u)*(u+u)*(a + -(u*u)) = d*(b*b) := by
    calc
      _ = ((u+u)*u)*(a + a + -((u+u)*u)) := by bring_nf
      _ = (a+s)*(a + a + -(a+s)) := by rw [hw]
      _ = a*a + -(s*s) := by bring_nf
      _ = d*(b*b) := by rw [hs]; bring_nf [norm]
  have hn : u+u ≠ 𝟘 := by
    intro e
    apply mul_ne hd (mul_ne hb hb)
    rw [← ht, e, zero_mul, zero_mul]
  have hv : d*((b*inv (u+u))*(b*inv (u+u))) = a + -(u*u) := by
    calc
      _ = d*(b*b) * (inv (u+u) * inv (u+u)) := by bring_nf
      _ = ((u+u)*(u+u)*(a + -(u*u))) * (inv (u+u) * inv (u+u)) := by rw [ht]
      _ = (a + -(u*u)) * ((u+u)*inv (u+u)) * ((u+u)*inv (u+u)) := by bring_nf
      _ = _ := by rw [mulI hn, mul1, mul1]
  dsimp only
  constructor
  · rw [hv]
    bring_nf
  calc
    _ = b * ((u+u)*inv (u+u)) := by bring_nf
    _ = b := by rw [mulI hn, mul1]

theorem reject_mixed {a b u v d s : F} (hr : u*u + d*(v*v) = a) (hi : u*v + v*u = b)
    (hs : s*s = norm d a b)
    (plusFail : ∀ r : F, r*r ≠ half (a+s))
    (minusFail : ∀ r : F, r*r ≠ half (a + -s)) : False := by
  have t : u*u = half (a + norm d u v) := by
    rw [← hr]
    exact Eq.trans (half_double _).symm (by bring_nf [half, norm])
  cases same_square ((norm_of_square hr hi).trans hs.symm) with
  | inl e => rw [e] at t; exact plusFail u t
  | inr e => rw [e] at t; exact minusFail u t

theorem reject_scalar {a u v d : F} (hd : d ≠ 𝟘)
    (hr : u*u + d*(v*v) = a) (hi : u*v + v*u = 𝟘)
    (realFail : ∀ r : F, r*r ≠ a)
    (imagFail : ∀ r : F, r*r ≠ a * inv d) : False := by
  by_cases h : u = 𝟘
  · rw [h, zero_mul, zero_add] at hr
    apply imagFail v
    calc
      _ = (v*v) * (d * inv d) := by rw [mulI hd, mul1]
      _ = d*(v*v) * inv d := by bring_nf
      _ = _ := by rw [hr]
  have t : ((𝟙 + 𝟙)*u)*v = 𝟘 := Eq.trans (by bring_nf) hi
  have hv := factor_zero (mul_ne two_ne h) t
  rw [hv, mul_zero, mul_zero, add0] at hr
  exact realFail u hr

section
variable {x : F} {h : ∀ r : F, r*r ≠ 𝟙 + x*x}

theorem coefficients {p : Ext x h} {a b : F} (e : p*p = ⟨a,b⟩) :
    p.re*p.re + (𝟙 + x*x)*(p.im*p.im) = a ∧ p.re*p.im + p.im*p.re = b :=
  ⟨congrArg Ext.re e, congrArg Ext.im e⟩

abbrev Test (p : Ext x h) :=
  {r : Ext x h // r*r = p} ⊕ PLift (∀ r : Ext x h, r*r ≠ p)

def success {u v a b : F}
    (e : u*u + (𝟙 + x*x)*(v*v) = a ∧ u*v + v*u = b) :
    Test (Ext.mk a b : Ext x h) :=
  .inl ⟨⟨u,v⟩, coordinates e.1 e.2⟩

variable [Roots F]

def scalar (a : F) : Test (Ext.mk a 𝟘 : Ext x h) :=
  let hd : 𝟙 + x*x ≠ 𝟘 := fun e => h 𝟘 ((mul_zero _).trans e.symm)
  match Roots.find a with
  | .inl ⟨u,hu⟩ =>
    success (u := u) (v := 𝟘) ⟨by rw [hu]; bring_nf, by bring_nf⟩
  | .inr nu =>
    match Roots.find (a * inv (𝟙 + x*x)) with
    | .inl ⟨v,hv⟩ =>
      success (u := 𝟘) (v := v) ⟨by
        rw [hv]
        calc
          _ = a * ((𝟙 + x*x) * inv (𝟙 + x*x)) := by bring_nf
          _ = a := by rw [mulI hd, mul1], by bring_nf⟩
    | .inr nv => .inr ⟨fun _ e =>
        reject_scalar hd (coefficients e).1 (coefficients e).2 nu.down nv.down⟩

def mixed (a b : F) (hb : b ≠ 𝟘) : Test (Ext.mk a b : Ext x h) :=
  let hd : 𝟙 + x*x ≠ 𝟘 := fun e => h 𝟘 ((mul_zero _).trans e.symm)
  match Roots.find (norm (𝟙 + x*x) a b) with
  | .inr ns => .inr ⟨fun _ e => ns.down _
      (norm_of_square (coefficients e).1 (coefficients e).2)⟩
  | .inl ⟨s,hs⟩ =>
    match Roots.find (half (a+s)) with
    | .inl ⟨u,hu⟩ => success (recover hd hb hs hu)
    | .inr nu =>
      match Roots.find (half (a + -s)) with
      | .inl ⟨u,hu⟩ =>
        have ht : -s * -s = norm (𝟙 + x*x) a b := Eq.trans (by bring_nf) hs
        success (recover hd hb ht hu)
      | .inr nv => .inr ⟨fun _ e =>
          reject_mixed (coefficients e).1 (coefficients e).2 hs nu.down nv.down⟩

instance roots : Roots (Ext x h) where
  find p := if hb : p.im = 𝟘 then
      (by cases p with
          | mk a b => dsimp only at hb; subst b; exact scalar a)
    else mixed p.re p.im hb
end

#print axioms scalar
#print axioms mixed
#print axioms roots
#print axioms two_ne
#print axioms norm_of_square
#print axioms recover
#print axioms reject_mixed
#print axioms reject_scalar
end Concise.FieldModel.Quadratic
