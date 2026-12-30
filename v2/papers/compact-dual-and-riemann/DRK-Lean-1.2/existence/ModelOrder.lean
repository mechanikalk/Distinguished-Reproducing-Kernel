import ModelTower
import ModelBaseNormalizer

/-! Adjoin the required square roots, preserve order and compare signs in the union. -/

set_option autoImplicit false
set_option genInjectivity false
set_option maxRecDepth 16000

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

end Concise.FieldModel.Quadratic

/-! A decision procedure for squares over a quadratic extension.
A candidate (u,v) for a square root of (a,b) must satisfy
  u² + d v² = a,  2uv = b,  (u² - d v²)² = a² - d b².
When b ≠ 0 we compute a square root s of the last right-hand side, try
u² = (a+s)/2 and u² = (a-s)/2, and recover v by division. The case b = 0
also allows u = 0, so we test a and a/d separately. -/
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

end Concise.FieldModel.Quadratic

namespace Concise.FieldModel.Ordered
open Base
variable {F : Type} [Base F]

/- The cone of a Base is only required to contain squares, be
   additive and pointed. We additionally carry a decidable total order. -/
structure Total (F : Type) [Base F] where
  dec : ∀ x : F, Decidable (pos x)
  total : ∀ x : F, pos x ∨ pos (-x)
  mul : ∀ {x y : F}, pos x → pos y → pos (x*y)

def numeral (F : Type) [Base F] (n : Nat) : F :=
  Nat.rec (motive := fun _ => F) 𝟘 (fun _ a => a + 𝟙) n

def Bounded (F : Type) [Base F] := ∀ x : F, ∃ n, pos (numeral F n + -x)

structure Rad (F : Type) [Base F] where
  d : F
  nd : pos d
  nonsquare : ∀ a : F, a*a ≠ d

def Cone (D : Rad F) (a b : F) :=
  (pos a ∧ pos (Quadratic.norm D.d a b)) ∨ (pos b ∧ pos (-Quadratic.norm D.d a b))

end Concise.FieldModel.Ordered

/- The canonical fraction (a−b)/d has a decidable sign and is bounded
   above by a, since d is positive. -/
namespace Concise.FieldModel.Ordered
open Rational

theorem rational_prod {x y : Diff} (hx : x.nn) (hy : y.nn) : (x*y).nn := by
  change x.a*y.b + x.b*y.a ≤ x.a*y.a + x.b*y.b
  rw [← N.add_sub_of_le hx, N.add_mul, N.add_mul, Nat.add_right_comm,
    Nat.add_right_comm (x.b*y.a), Nat.add_comm (x.b*y.b)]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hy) _

def rationalTotal : Total Rational.Q where
  dec x := Nat.decLe (unpack x).num.b (unpack x).num.a
  total x := by
    rcases Nat.le_total (unpack x).num.b (unpack x).num.a with h|h
    · exact .inl h
    exact .inr (nn_pack (Raw.opp (unpack x)) h)
  mul {x y} hx hy := nn_pack (Raw.times (unpack x) (unpack y))
    (rational_prod (x:=(unpack x).num) (y:=(unpack y).num) hx hy)

theorem rational_numeral (n : Nat) :
    numeral Rational.Q n = pack ⟨⟨n,0⟩,1,Nat.zero_lt_one⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change plus (numeral Rational.Q n) (pack Raw.one) = _
    rw [ih,plus_pack]
    apply congrArg pack
    refine Raw.ext ?_ rfl
    change Diff.mk (n*1+1) 0 = Diff.mk (n+1) 0
    rw [Nat.mul_one]

theorem rationalBounded : Bounded Rational.Q := by
  intro x
  let r := unpack x
  refine ⟨r.num.a,?_⟩
  change nn (plus (numeral Rational.Q r.num.a) (pack (Raw.opp r)))
  rw [rational_numeral,plus_pack]
  apply nn_pack
  change 0*r.den + r.num.a*1 ≤ r.num.a*r.den + r.num.b*1
  rw [Nat.zero_mul,Nat.zero_add]
  exact Nat.le_trans (Nat.mul_le_mul_left _ r.pos) (Nat.le_add_right _ _)

end Concise.FieldModel.Ordered

namespace Concise.FieldModel.Ordered
open Base
open Quadratic (norm)
variable {F : Type} [Base F]

/- If u is nonnegative and its square dominates that of v, then
   the sum is nonnegative even when v has the other sign. -/
theorem prod_dominates (s : Total F) {u v : F} (hu : pos u)
    (gap : pos (u*u + -(v*v))) : pos (u+v) := by
  rcases s.total (u+v) with h | h
  · exact h
  have sub : pos (u + -v) := by
    rw [show u + -v = (u+u) + -(u+v) by bring_nf]
    exact pos_add _ _ (pos_add _ _ hu hu) h
  have z : u*u + -(v*v) = 𝟘 :=
    pos_cancel _ _ gap (s.mul sub h)
      (show (u*u + -(v*v)) + (u + -v) * -(u+v) = 𝟘 by bring_nf)
  rcases Quadratic.same_square (Quadratic.sub_zero z) with same | opp
  · rw [← same]
    exact pos_add _ _ hu hu
  rw [opp,neg_add]
  exact (zero_mul (𝟘 : F)) ▸ pos_square (𝟘 : F)

theorem prod_cross (s : Total F) (D : Rad F) {a b c d : F}
    (pa : pos a) (na : pos (norm D.d a b)) (pd : pos d) (nd : pos (-norm D.d c d)) :
    pos (a*d+b*c) := by
  apply prod_dominates s (s.mul pa pd)
  rw [show a*d*(a*d) + -(b*c*(b*c)) =
    norm D.d a b * (d*d) + (b*b) * -norm D.d c d by bring_nf [norm]]
  exact pos_add _ _ (s.mul na (pos_square d)) (s.mul (pos_square b) nd)

/- Norms multiply. Equal signs make the constant coordinate
   decisive, opposite signs make the root coefficient decisive. -/
theorem cone_mul (s : Total F) (D : Rad F) {a b c d : F} :
    Cone D a b → Cone D c d → Cone D (a*c + D.d*(b*d)) (a*d+b*c) := by
  have factor : norm D.d (a*c + D.d*(b*d)) (a*d+b*c) =
      norm D.d a b * norm D.d c d := by bring_nf [norm]
  unfold Cone
  rw [factor]
  rintro (⟨pa,na⟩|⟨pb,nb⟩) (⟨pc,nc⟩|⟨pd,nd⟩)
  · refine .inl ⟨prod_dominates s (s.mul pa pc) ?_,s.mul na nc⟩
    rw [show a*c*(a*c) + -(D.d*(b*d)*(D.d*(b*d))) =
      norm D.d a b * (c*c) + D.d*(b*b) * norm D.d c d by bring_nf [norm]]
    exact pos_add _ _ (s.mul na (pos_square c)) (s.mul (s.mul D.nd (pos_square b)) nc)
  · refine .inr ⟨prod_cross s D pa na pd nd,?_⟩
    rw [← mul_neg]
    exact s.mul na nd
  · refine .inr ⟨?_,?_⟩
    · rw [show a*d + b*c = c*b + d*a by bring_nf]
      exact prod_cross s D pc nc pb nb
    rw [← neg_mul]
    exact s.mul nb nc
  · refine .inl ⟨?_,?_⟩
    · rw [addC]
      apply prod_dominates s (s.mul D.nd (s.mul pb pd))
      rw [show D.d*(b*d)*(D.d*(b*d)) + -(a*c*(a*c)) =
        -norm D.d a b * (c*c) + D.d*(b*b) * -norm D.d c d by bring_nf [norm]]
      exact pos_add _ _ (s.mul nb (pos_square c)) (s.mul (s.mul D.nd (pos_square b)) nd)
    have hp := s.mul nb nd
    rw [neg_mul,mul_neg,neg_neg] at hp
    exact hp

end Concise.FieldModel.Ordered

namespace Concise.FieldModel.Ordered
open Base
variable {F : Type} [Base F]
open Quadratic (norm norm_ne mul_ne factor_zero sq_zero)
variable {a b c d : F}

theorem nn_zero : pos (𝟘 : F) := by
  have p : pos ((𝟘 : F)*𝟘) := pos_square (𝟘 : F)
  rw [zero_mul] at p
  exact p

theorem nn_one : pos (𝟙 : F) := by
  have p : pos ((𝟙 : F)*𝟙) := pos_square (𝟙 : F)
  rw [mul1] at p
  exact p

theorem opposite_zero (ha : pos a) (hb : pos (-a)) : a=𝟘 :=
  pos_cancel _ _ ha hb (addN _)

theorem rad_nonzero (D : Rad F) : D.d ≠ 𝟘 :=
  fun e => D.nonsquare 𝟘 ((zero_mul _).trans e.symm)

theorem cone_emb (D : Rad F) (x : F) : Cone D x 𝟘 ↔ pos x := by
  unfold Cone norm
  rw [zero_mul, mul_zero, neg_zero, add0]
  constructor
  · rintro (h|h)
    · exact h.1
    have z := sq_zero (opposite_zero (pos_square x) h.2)
    rw [z]
    exact nn_zero
  exact fun p => .inl ⟨p,pos_square x⟩

theorem cone_square (s : Total F) (D : Rad F) (a b : F) :
    Cone D (a*a + D.d*(b*b)) (a*b+b*a) := by
  left
  refine ⟨pos_add _ _ (pos_square a) (s.mul D.nd (pos_square b)),?_⟩
  rw [← Quadratic.norm_of_square (u:=a) (v:=b) (d:=D.d) rfl rfl]
  exact pos_square _

theorem cone_total (s : Total F) (D : Rad F) (a b : F) :
    Cone D a b ∨ Cone D (-a) (-b) := by
  have eq : norm D.d (-a) (-b) = norm D.d a b := by bring_nf [norm]
  unfold Cone
  rw [eq]
  rcases s.total (norm D.d a b) with p|p
  · exact (s.total a).imp (fun h => .inl ⟨h,p⟩) (fun h => .inl ⟨h,p⟩)
  exact (s.total b).imp (fun h => .inr ⟨h,p⟩) (fun h => .inr ⟨h,p⟩)

def cone_dec (s : Total F) (D : Rad F) (a b : F) : Decidable (Cone D a b) := by
  unfold Cone
  letI := s.dec a
  letI := s.dec b
  letI := s.dec (norm D.d a b)
  letI := s.dec (-norm D.d a b)
  exact inferInstance

theorem cone_cancel (s : Total F) (D : Rad F) {a b c d : F} :
    Cone D a b → Cone D c d → a+c=𝟘 → b+d=𝟘 → a=𝟘 ∧ b=𝟘 := by
  intro x y e f
  have ec := neg_unique e
  have ed := neg_unique f
  subst c d
  have eq : norm D.d (-a) (-b) = norm D.d a b := by bring_nf [norm]
  unfold Cone at y
  rw [eq] at y
  have zero (z : norm D.d a b = 𝟘) : a=𝟘 ∧ b=𝟘 := by
    by_cases ha : a=𝟘
    · by_cases hb : b=𝟘
      · exact ⟨ha,hb⟩
      exact (norm_ne D.nonsquare (fun _ h => hb h) z).elim
    exact (norm_ne D.nonsquare (fun h _ => ha h) z).elim
  rcases x with u|u <;> rcases y with v|v
  · have ha := opposite_zero u.1 v.1
    have np := u.2
    unfold norm at np
    rw [ha,zero_mul,zero_add] at np
    exact ⟨ha,sq_zero (factor_zero (rad_nonzero D)
      (opposite_zero (s.mul D.nd (pos_square b)) np))⟩
  · exact zero (opposite_zero u.2 v.2)
  · exact zero (opposite_zero v.2 u.2)
  have hb := opposite_zero u.1 v.1
  have np := u.2
  unfold norm at np
  rw [hb,zero_mul,mul_zero,neg_zero,add0] at np
  exact ⟨sq_zero (opposite_zero (pos_square a) np),hb⟩

theorem cone_succ (s : Total F) (D : Rad F) (x : Cone D a b) :
    Cone D (𝟙+a) b := by
  rcases x with h|h
  · left
    refine ⟨pos_add _ _ nn_one h.1,?_⟩
    have e : norm D.d (𝟙+a) b = 𝟙+(a+a)+norm D.d a b := by bring_nf [norm]
    rw [e]
    exact pos_add _ _ (pos_add _ _ nn_one (pos_add _ _ h.1 h.1)) h.2
  rcases s.total (norm D.d (𝟙+a) b) with p|p
  · rcases s.total (𝟙+a) with q|q
    · exact .inl ⟨q,p⟩
    have e : norm D.d (𝟙+a) b + -norm D.d a b + (-(𝟙+a) + -(𝟙+a)) = -𝟙 := by
      bring_nf [norm]
    have bad := pos_add _ _ (pos_add _ _ p h.2) (pos_add _ _ q q)
    exact (one_ne_zero (opposite_zero nn_one (Eq.mp (congrArg pos e) bad))).elim
  exact .inr ⟨h.1,p⟩

end Concise.FieldModel.Ordered

namespace Concise.FieldModel.Ordered
open Base
variable {F : Type} [Base F]
open Quadratic (norm norm_ne mul_ne factor_zero sq_zero)
variable {a b c d : F}

/- If the first summand is nonzero, divide through by it. The
   formula for the reciprocal uses the nonvanishing quadratic norm.
   A negative reciprocal would give a nonnegative product equal to -1. -/
theorem cone_add (s : Total F) (D : Rad F) {a b c d : F} :
    Cone D a b → Cone D c d → Cone D (a+c) (b+d) := by
  intro x y
  by_cases nz : a=𝟘 ∧ b=𝟘
  · rw [nz.1,nz.2,zero_add,zero_add]
    exact y
  let r := inv (norm D.d a b)
  let u := a*r
  let v := -b*r
  have f : a*u + D.d*(b*v) = 𝟙 := by
    calc
      _ = norm D.d a b * r := by unfold u v; bring_nf [norm]
      _ = 𝟙 := mulI (norm_ne D.nonsquare (fun ha hb => nz ⟨ha,hb⟩))
  have g : a*v + b*u = 𝟘 := by unfold u v; bring_nf
  have p : Cone D u v := by
    rcases cone_total s D u v with w|w
    · exact w
    have neg := cone_mul s D x w
    rw [show a * -u + D.d*(b * -v) = -(a*u+D.d*(b*v)) by bring_nf,
        show a * -v + b * -u = -(a*v+b*u) by bring_nf,f,g,neg_zero] at neg
    exact (one_ne_zero (opposite_zero nn_one ((cone_emb D _).mp neg))).elim
  have z := cone_mul s D x (cone_succ s D (cone_mul s D p y))
  have h : a*(𝟙+(u*c+D.d*(v*d)))+D.d*(b*(u*d+v*c)) = a+c := by
    calc
      _ = a+(a*u+D.d*(b*v))*c+D.d*((a*v+b*u)*d) := by bring_nf
      _ = _ := by rw [f,g]; bring_nf
  have k : a*(u*d+v*c)+b*(𝟙+(u*c+D.d*(v*d))) = b+d := by
    calc
      _ = b+(a*u+D.d*(b*v))*d+(a*v+b*u)*c := by bring_nf
      _ = _ := by rw [f,g]; bring_nf
  rw [h,k] at z
  exact z

end Concise.FieldModel.Ordered

/-! The extension takes any nonnegative nonsquare as the radicand.
    The sign is computed from both coefficients and the norm. -/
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

end Concise.FieldModel.Ordered

/-! Recover a square root from the norm and the two candidate
    squares of its first coefficient. The norm identities and
    rejection proofs hold for every nonzero radicand. -/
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

end Concise.FieldModel.Ordered

namespace Concise.FieldModel.Ordered
open Base
variable {F : Type} [Base F]

def ext_total (s : Total F) (D : Rad F) : Total (Ext s D) where
  dec x := cone_dec s D x.re x.im
  total x := cone_total s D x.re x.im
  mul := fun h k => cone_mul s D h k

structure Floor where
  L : Level
  order : Total L.F
  bound : Bounded L.F

def start : Floor :=
  ⟨⟨Rational.Q,Rational.base,Rational.roots,Rational.listing⟩,rationalTotal,rationalBounded⟩

structure Insertion (A : Floor) (x : A.L.F) where
  B : Floor
  map : Emb A.L.F B.L.F
  reflects : ∀ a, pos (map.send a) ↔ pos a
  root : pos x → ∃ y, y*y = map.send x

/- Only nonnegative nonsquares trigger an enlargement. A former
   element cannot acquire a new sign under this inclusion. -/
def insertRoot (A : Floor) (x : A.L.F) : Insertion A x :=
  letI := A.order.dec x
  if h : pos x then
    match Roots.find x with
    | .inl y => ⟨A,Emb.ident,fun _ => Iff.rfl,fun _ => ⟨y.val,y.property⟩⟩
    | .inr m =>
      let D : Rad A.L.F := ⟨x,h,m.down⟩
      let B : Floor := ⟨⟨Ext A.order D,field,roots,listing A.order D A.L.listing⟩,
        ext_total A.order D,ext_bounded A.order D A.bound⟩
      ⟨B,emb A.order D,cone_emb D,fun _ => ⟨_,adjoined A.order D⟩⟩
  else ⟨A,Emb.ident,fun _ => Iff.rfl,fun p => (h p).elim⟩

def combineEmb {G H : Type} [Base G] [Base H] (i : Emb F G) (j : Emb G H) :
    Emb F H where
  send a := j.send (i.send a)
  inj := fun h => i.inj (j.inj h)
  zero := (congrArg j.send i.zero).trans j.zero
  one := (congrArg j.send i.one).trans j.one
  add x y := (congrArg j.send (i.add x y)).trans (j.add _ _)
  mul x y := (congrArg j.send (i.mul x y)).trans (j.mul _ _)
  neg x := (congrArg j.send (i.neg x)).trans (j.neg _)
  inv x := (congrArg j.send (i.inv x)).trans (j.inv _)

structure Double (A : Floor) (x : A.L.F) extends Insertion A x where
  pyth : ∃ y, y*y = map.send (𝟙+x*x)

/- Keep the old tower interface. At the same code we also process x
   itself, so that every positive element eventually has a root. -/
def both (A : Floor) (x : A.L.F) : Double A x :=
  let u := insertRoot A x
  let v := insertRoot u.B (u.map.send (𝟙+x*x))
  { B := v.B
    map := combineEmb u.map v.map
    reflects a := (v.reflects _).trans (u.reflects a)
    root := by
      intro hx
      obtain ⟨y,eq⟩ := u.root hx
      exact ⟨v.map.send y,(v.map.mul _ _).symm.trans (congrArg v.map.send eq)⟩
    pyth := v.root ((u.reflects _).mpr (pos_add _ _ nn_one (pos_square x))) }

end Concise.FieldModel.Ordered

namespace Concise.FieldModel.Ordered
open Base
variable {F : Type} [Base F]

/- A reader assigns every natural code a value at the current level.
   Only codes born at the next level need new readings. -/
structure Reader where
  A : Floor
  get : Nat → A.L.F

def next (S : Reader) (n : Nat) (d : Double S.A (S.get n)) : Reader :=
  ⟨d.B,fun k => if index k = n+1 then d.B.L.listing.decode (split k).2
    else d.map.send (S.get k)⟩

def levels : Nat → Reader :=
  Nat.rec (motive := fun _ => Reader) ⟨start,fun k => start.L.listing.decode (split k).2⟩
    (fun n S => next S n (both S.A (S.get n)))

theorem at_home (S : Reader) (n : Nat) (d : Double S.A (S.get n))
    (x : d.B.L.F) : (next S n d).get (code d.B.L (n+1) x) = x := by
  change (if index (pair (n+1) (d.B.L.listing.encode x)) = n+1 then
      d.B.L.listing.decode (split (pair (n+1) (d.B.L.listing.encode x))).2
      else d.map.send (S.get (pair (n+1) (d.B.L.listing.encode x)))) = x
  have eq : index (pair (n+1) (d.B.L.listing.encode x)) = n+1 := index_code _ _ x
  rw [if_pos eq,split_pair]
  exact d.B.L.listing.back x

theorem at_past (S : Reader) (n : Nat) (d : Double S.A (S.get n))
    (k : Nat) (h : index k ≤ n) :
    (next S n d).get k = d.map.send (S.get k) :=
  if_neg (show index k ≠ n+1 from fun eq =>
    Nat.not_succ_le_self n (Nat.le_trans (Nat.le_of_eq eq.symm) h))

def stageStep (n : Nat) := both (levels n).A ((levels n).get n)

def series : Tower where
  level n := ⟨(levels n).A.L,(levels n).get⟩
  emb n := (stageStep n).map
  home n := by
    cases n with
    | zero =>
      intro x
      change start.L.listing.decode (split (pair 0 (start.L.listing.encode x))).2 = x
      rw [split_pair]
      exact start.L.listing.back x
    | succ n => exact at_home (levels n) n (stageStep n)
  past n := at_past (levels n) n (stageStep n)
  adjoin n := (stageStep n).pyth

theorem reflects (n : Nat) (a : series.At n) :
    pos ((series.emb n).send a) ↔ pos a := (stageStep n).reflects a

theorem positive_root (n : Nat) (h : pos (series.read n n)) :
    ∃ y, y*y = (series.emb n).send (series.read n n) :=
  (stageStep n).root h

def ordering (n : Nat) : Total (series.At n) := (levels n).A.order

end Concise.FieldModel.Ordered

namespace Concise.FieldModel.Ordered
open Base
variable {F : Type} [Base F]

/- Compare the intrinsic sign of two readings after moving to a
   common stage. A reading can always be recovered from its own key. -/
def nonneg (x : series.Limit) : Prop :=
  pos (series.read (index (series.key x)) (series.key x))

theorem preserve {n m : Nat} (le : n ≤ m) (a : series.At n) :
    ∃ b : series.At m, series.atStage m b = series.atStage n a ∧ (Base.pos b ↔ Base.pos a) := by
  induction le with
  | refl => exact ⟨a,rfl,Iff.rfl⟩
  | @step m _ ih =>
    obtain ⟨b,eq,pos⟩ := ih
    exact ⟨_,(series.embed_next m b).trans eq,(reflects m b).trans pos⟩

/- Compare any representative and the canonical reading in a common stage. -/
theorem sign_at (n : Nat) (a : series.At n) :
    nonneg (series.atStage n a) ↔ Base.pos a := by
  let x := series.atStage n a
  let m := index (series.key x)
  obtain ⟨b,eb,pb⟩ := preserve (Nat.le_add_right n m) a
  obtain ⟨c,ec,pc⟩ := preserve (Nat.le_add_left m n) (series.read m (series.key x))
  have eq := series.at_inj (n+m) ((ec.trans (series.read_key x (Nat.le_refl m))).trans eb.symm)
  exact pc.symm.trans (eq.symm ▸ pb)

/- The code n of x is already active at stage n. The request at
   that very stage handles x, including when x was born earlier. -/
theorem root_iff (x : series.Limit) :
    nonneg x ↔ ∃ y, series.mul y y = x := by
  constructor
  · intro hx
    let n := series.key x
    let a := series.read n n
    have eq : series.atStage n a = x := series.read_key x (index_le _)
    have p := (sign_at n a).mp (eq.symm ▸ hx)
    obtain ⟨y,hy⟩ := positive_root n p
    refine ⟨series.atStage (n+1) y,?_⟩
    exact (series.at_mul _ _ _).trans ((congrArg (series.atStage _) hy).trans
      ((series.embed_next n a).trans eq))
  rintro ⟨y,rfl⟩
  obtain ⟨n,a,rfl⟩ := series.represent y
  rw [series.at_mul]
  exact (sign_at n _).mpr (pos_square a)

theorem both_signs (x : series.Limit) : nonneg x ∨ nonneg (series.neg x) := by
  obtain ⟨n,a,rfl⟩ := series.represent x
  rw [series.at_neg]
  exact ((ordering n).total a).imp (sign_at n a).mpr (sign_at n (-a)).mpr

end Concise.FieldModel.Ordered
