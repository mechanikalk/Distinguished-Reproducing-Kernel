import ModelOrder
import ModelFieldNormalizer

/-! Build the complex field of the example and its Hermitian plane. -/

set_option autoImplicit false
set_option genInjectivity false
set_option maxRecDepth 16000

/-!
Complexification of a field whose involution is the identity.
Anisotropy makes a²+b² invertible for every nonzero pair. Norm closure in
the ground field represents each pair's norm by one square. Those two
representatives are the coordinates of a witness for norm closure here.
-/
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

end Cplx

end Concise.ClaudeModel

namespace Concise.FieldModel
open ClaudeModel

@[implicit_reducible] def Tower.model (T : Tower) : Fld T.Limit where
  zero := T.zero
  one := T.one
  add := T.add
  mul := T.mul
  neg := T.neg
  inv := T.inv
  conj := id
  add_assoc := T.add_assoc
  add_comm := T.add_comm
  add_zero := T.add_zero
  add_neg := T.add_neg
  mul_assoc := T.mul_assoc
  mul_comm := T.mul_comm
  mul_one := T.mul_one
  mul_add := T.mul_add
  mul_inv := T.mul_inv
  conj_add := fun _ _ => rfl
  conj_mul := fun _ _ => rfl
  conj_conj := fun _ => rfl
  one_ne_zero := T.one_ne_zero
  dec := fun x y => match T.dec x y with
    | .isTrue h => .inl h
    | .isFalse h => .inr h
  aniso := T.aniso
  pyth := T.pyth

end Concise.FieldModel

namespace Concise.FieldModel.Mesh
open ClaudeModel ClaudeModel.Fld
variable {F : Type} [Fld F]

def Square (x : F) := ∃ y : F, y*y=x

end Concise.FieldModel.Mesh

namespace Concise.FieldModel.Euclid
open ClaudeModel ClaudeModel.Fld

def Line := Ordered.series.Limit
instance lineField : Fld Line := Ordered.series.model

theorem stable (x : Line) : x†=x := rfl

abbrev Complex := Cplx Line
instance complexField : Fld Complex := Cplx.field stable

theorem square_iff (x : Line) : Ordered.nonneg x ↔ Mesh.Square x := Ordered.root_iff x

theorem total (x : Line) : Mesh.Square x ∨ Mesh.Square (-x) :=
  (Ordered.both_signs x).imp (square_iff _).mp (square_iff _).mp

end Concise.FieldModel.Euclid

/-! The Hermitian plane over a field with involution. `Q x y` says that the homogeneous points
`(1, x)` and `(1, y)` are orthogonal for the compact form. Everything here is algebra on pairs. -/

namespace Concise.ClaudeModel
open Fld
variable {F : Type} [Fld F]

abbrev Pt (F : Type) := F × F

def h (x y : Pt F) : F := x.1 * y.1† + x.2 * y.2†
def det (x y : Pt F) : F := x.1 * y.2 + -(x.2 * y.1)
def sm (c : F) (x : Pt F) : Pt F := (c * x.1, c * x.2)
def perp (x : Pt F) : Pt F := (-(x.2†), x.1†)
def Q (x y : Pt F) : Prop := h x y = -𝟙
def po : Pt F := (𝟘, 𝟘)
def pe : Pt F := (𝟙, 𝟘)
def pf : Pt F := (𝟘, 𝟙)

omit [Fld F] in
theorem pair_eq {a b c d : F} (p : a = c) (q : b = d) : (a, b) = (c, d) := by rw [p, q]

theorem neg_inj {a b : F} (p : -a = -b) : a = b := by
  have k : - -a = - -b := congrArg (fun t : F => -t) p
  rw [neg_neg, neg_neg] at k
  exact k

theorem neg_one_ne_zero : (-𝟙 : F) ≠ 𝟘 := fun p =>
  Fld.one_ne_zero (neg_inj (p.trans neg_zero.symm))

theorem inv_cancel {a j : F} (p : a * j = 𝟙) (b : F) : j * (a * b) = b := by
  have k : j * (a * b) = a * j * b := by fring
  rw [k, p, one_mul]

theorem mul_cancel {a b c : F} (ha : a ≠ 𝟘) (p : a * b = a * c) : b = c := by
  have k : Fld.inv a * (a * b) = Fld.inv a * (a * c) := congrArg (fun t => Fld.inv a * t) p
  rw [inv_cancel (mulI ha), inv_cancel (mulI ha)] at k
  exact k

theorem mul_ne {a b : F} (ha : a ≠ 𝟘) (hb : b ≠ 𝟘) : a * b ≠ 𝟘 := fun p =>
  hb (mul_cancel ha (p.trans (mul_zero a).symm))

theorem cj_ne {a : F} (ha : a ≠ 𝟘) : a† ≠ 𝟘 := fun p =>
  ha (by rw [← cjJ a, p, cj0])

theorem decP (x y : Pt F) : x = y ∨ x ≠ y := by
  rcases Fld.dec x.1 y.1 with p | p
  · rcases Fld.dec x.2 y.2 with q | q
    · exact .inl (pair_eq p q)
    · exact .inr fun k => q (congrArg Prod.snd k)
  · exact .inr fun k => p (congrArg Prod.fst k)

theorem norm_ne {x : Pt F} (hx : x ≠ po) : h x x ≠ 𝟘 := fun k =>
  hx (pair_eq (Fld.aniso x.1 x.2 k).1 (Fld.aniso x.1 x.2 k).2)

theorem h_po (y : Pt F) : h po y = 𝟘 := by fring [h, po]
theorem h_pe (x : Pt F) : h x pe = x.1 := by fring [h, pe]
theorem h_pf (x : Pt F) : h x pf = x.2 := by fring [h, pf]
theorem h_sm_right (c : F) (x k : Pt F) : h x (sm c k) = c† * h x k := by fring [h, sm]
theorem h_sm_left (c : F) (x k : Pt F) : h (sm c x) k = c * h x k := by fring [h, sm]

theorem pe_ne : (pe : Pt F) ≠ po := fun k => Fld.one_ne_zero (congrArg Prod.fst k)
theorem pf_ne : (pf : Pt F) ≠ po := fun k => Fld.one_ne_zero (congrArg Prod.snd k)

theorem not_Q_po (y : Pt F) : ¬Q po y := fun k =>
  neg_one_ne_zero (k.symm.trans (h_po y))

/-- Every point other than the origin has a polar partner. -/
theorem nbr {x : Pt F} (hx : x ≠ po) : ∃ z, Q x z := by
  obtain ⟨n, hn⟩ : ∃ n, h x x * n = 𝟙 := ⟨_, mulI (norm_ne hx)⟩
  refine ⟨(-(x.1 * n†), -(x.2 * n†)), ?_⟩
  have a : h x (-(x.1 * n†), -(x.2 * n†)) = -(h x x * n) := by fring [h]
  exact a.trans (congrArg (fun t : F => -t) hn)

theorem origin_iff {x : Pt F} : (∀ y, ¬Q x y) ↔ x = po := by
  constructor
  · intro H
    rcases decP x po with p | p
    · exact p
    · obtain ⟨z, hz⟩ := nbr p
      exact absurd hz (H z)
  · intro p y
    rw [p]
    exact not_Q_po y

/-- Independent points have a common polar partner. -/
theorem common {k x : Pt F} (hd : det k x ≠ 𝟘) : ∃ z, Q k z ∧ Q x z := by
  obtain ⟨d, hd'⟩ : ∃ d, det k x * d = 𝟙 := ⟨_, mulI hd⟩
  refine ⟨(((k.2 + -x.2) * d)†, ((x.1 + -k.1) * d)†), ?_, ?_⟩
  · have a : h k (((k.2 + -x.2) * d)†, ((x.1 + -k.1) * d)†) = -(det k x * d) := by fring [h, det]
    exact a.trans (congrArg (fun t : F => -t) hd')
  · have a : h x (((k.2 + -x.2) * d)†, ((x.1 + -k.1) * d)†) = -(det k x * d) := by fring [h, det]
    exact a.trans (congrArg (fun t : F => -t) hd')

theorem radial_det {k x : Pt F} (r : k = x ∨ ¬∃ z, Q k z ∧ Q x z) : det k x = 𝟘 := by
  rcases Fld.dec (det k x) 𝟘 with p | p
  · exact p
  · rcases r with r | r
    · rw [← r]; fring [det]
    · exact absurd (common p) r

/-- Dependent points are proportional. -/
theorem dep {k x : Pt F} (hk : k ≠ po) (hd : det k x = 𝟘) : ∃ c, x = sm c k := by
  rcases Fld.dec k.1 𝟘 with p | p
  · rcases Fld.dec k.2 𝟘 with q | q
    · exact absurd (pair_eq p q) hk
    · obtain ⟨j, hj⟩ : ∃ j, k.2 * j = 𝟙 := ⟨_, mulI q⟩
      refine ⟨x.2 * j, pair_eq ?_ ?_⟩
      · have a : x.2 * j * k.1 = x.1 * (k.2 * j) + j * det k x := by fring [det]
        rw [a, hj, hd, mul1, mul_zero, add0]
      · have a : x.2 * j * k.2 = x.2 * (k.2 * j) := by fring
        rw [a, hj, mul1]
  · obtain ⟨j, hj⟩ : ∃ j, k.1 * j = 𝟙 := ⟨_, mulI p⟩
    refine ⟨x.1 * j, pair_eq ?_ ?_⟩
    · have a : x.1 * j * k.1 = x.1 * (k.1 * j) := by fring
      rw [a, hj, mul1]
    · have a : x.1 * j * k.2 = x.2 * (k.1 * j) + -(j * det k x) := by fring [det]
      rw [a, hj, hd, mul1, mul_zero, neg_zero, add0]

theorem radial_sm (c : F) (k : Pt F) : k = sm c k ∨ ¬∃ z, Q k z ∧ Q (sm c k) z := by
  rcases Fld.dec c 𝟙 with p | p
  · refine .inl (pair_eq ?_ ?_)
    · rw [p, one_mul]
    · rw [p, one_mul]
  · refine .inr fun ⟨z, a, b⟩ => p ?_
    have b' : h (sm c k) z = -𝟙 := b
    have a' : h k z = -𝟙 := a
    rw [h_sm_left, a'] at b'
    have k' : c * -𝟙 = -c := by fring
    exact neg_inj (k'.symm.trans b')

theorem same_half {k x y : Pt F}
    (S : ∀ w, (k = w ∨ ¬∃ z, Q k z ∧ Q w z) → (Q x w ↔ Q y w)) (hc : h x k ≠ 𝟘) :
    h y k = h x k := by
  obtain ⟨j, hj⟩ : ∃ j, h x k * j = 𝟙 := ⟨_, mulI hc⟩
  have qx : Q x (sm ((-j)†) k) := by
    have a : h x (sm ((-j)†) k) = -(h x k * j) := by rw [h_sm_right]; fring
    exact a.trans (congrArg (fun t : F => -t) hj)
  have qy : h y (sm ((-j)†) k) = -𝟙 := (S _ (radial_sm _ k)).mp qx
  rw [h_sm_right] at qy
  have a : (-j)†† * h y k = -(h y k * j) := by fring
  have b : h y k * j = 𝟙 := neg_inj (a.symm.trans qy)
  have c : h y k = h y k * j * h x k := by
    have d : h y k * j * h x k = h y k * (h x k * j) := by fring
    rw [d, hj, mul1]
  rw [c, b, one_mul]

/-- Agreement of all tests along the pencil of `k` is agreement of the `k` coordinate. -/
theorem same_iff {k : Pt F} (hk : k ≠ po) {x y : Pt F} :
    (∀ w, (k = w ∨ ¬∃ z, Q k z ∧ Q w z) → (Q x w ↔ Q y w)) ↔ h x k = h y k := by
  constructor
  · intro S
    rcases Fld.dec (h x k) 𝟘 with a | a
    · rcases Fld.dec (h y k) 𝟘 with b | b
      · rw [a, b]
      · exact same_half (fun w r => (S w r).symm) b
    · exact (same_half S a).symm
  · intro E w r
    obtain ⟨c, rfl⟩ := dep hk (radial_det r)
    show h x (sm c k) = -𝟙 ↔ h y (sm c k) = -𝟙
    rw [h_sm_right, h_sm_right, E]

end Concise.ClaudeModel
