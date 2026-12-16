import Lean

/-! The ring normalizer is adapted from ClaudeField.lean in the companion model.
The intermediate fields do not yet have square roots of sums of squares. -/

set_option genInjectivity false
namespace Concise.FieldModel

class Base (F : Type) where
  zero : F
  one : F
  add : F → F → F
  mul : F → F → F
  neg : F → F
  inv : F → F
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  add_zero : ∀ a, add a zero = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  mul_one : ∀ a, mul a one = a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv : ∀ a, a ≠ zero → mul a (inv a) = one
  inv_zero : inv zero = zero
  one_ne_zero : one ≠ zero
  dec : ∀ a b : F, Decidable (a = b)
  pos : F → Prop
  pos_square : ∀ a, pos (mul a a)
  pos_add : ∀ a b, pos a → pos b → pos (add a b)
  pos_cancel : ∀ a b, pos a → pos b → add a b = zero → a = zero

structure Listing (F : Type) where
  encode : F → Nat
  decode : Nat → F
  back : ∀ x, decode (encode x) = x

namespace Base
variable {F : Type} [Base F]

instance : Add F := ⟨Base.add⟩
instance : Mul F := ⟨Base.mul⟩
instance : Neg F := ⟨Base.neg⟩
scoped notation "𝟘" => Base.zero
scoped notation "𝟙" => Base.one
instance decEq : DecidableEq F := Base.dec

theorem addA (a b c : F) : a + b + c = a + (b + c) := Base.add_assoc a b c
theorem addC (a b : F) : a + b = b + a := Base.add_comm a b
theorem add0 (a : F) : a + 𝟘 = a := Base.add_zero a
theorem addN (a : F) : a + -a = 𝟘 := Base.add_neg a
theorem mulA (a b c : F) : a * b * c = a * (b * c) := Base.mul_assoc a b c
theorem mulC (a b : F) : a * b = b * a := Base.mul_comm a b
theorem mul1 (a : F) : a * 𝟙 = a := Base.mul_one a
theorem mulD (a b c : F) : a * (b + c) = a * b + a * c := Base.mul_add a b c
theorem mulI {a : F} (h : a ≠ 𝟘) : a * Base.inv a = 𝟙 := Base.mul_inv a h
theorem zero_add (a : F) : 𝟘 + a = a := (addC _ _).trans (add0 a)
theorem neg_add (a : F) : -a + a = 𝟘 := (addC _ _).trans (addN a)
theorem one_mul (a : F) : 𝟙 * a = a := (mulC _ _).trans (mul1 a)
theorem add_left_comm (a b c : F) : a + (b + c) = b + (a + c) := by
  rw [← addA, addC a b, addA]
theorem mul_left_comm (a b c : F) : a * (b * c) = b * (a * c) := by
  rw [← mulA, mulC a b, mulA]
theorem add_cancel {a b c : F} (h : a + b = a + c) : b = c := by
  have k : -a + (a + b) = -a + (a + c) := congrArg (fun t => -a + t) h
  rw [← addA, ← addA, neg_add, zero_add, zero_add] at k
  exact k
theorem add_mul (a b c : F) : (a + b) * c = a * c + b * c := by
  rw [mulC, mulD, mulC c a, mulC c b]
theorem mul_zero (a : F) : a * 𝟘 = 𝟘 := by
  have k : a * 𝟘 + a * 𝟘 = a * 𝟘 + 𝟘 := by rw [← mulD, add0, add0]
  exact add_cancel k
theorem zero_mul (a : F) : 𝟘 * a = 𝟘 := (mulC _ _).trans (mul_zero a)
theorem neg_unique {a b : F} (h : a + b = 𝟘) : b = -a :=
  add_cancel (h.trans (addN a).symm)
theorem neg_neg (a : F) : - -a = a := (neg_unique (neg_add a)).symm
theorem neg_zero : -(𝟘 : F) = 𝟘 := (neg_unique (add0 (𝟘 : F))).symm
theorem neg_mul (a b : F) : -a * b = -(a * b) :=
  neg_unique (by rw [← add_mul, addN, zero_mul])
theorem mul_neg (a b : F) : a * -b = -(a * b) :=
  neg_unique (by rw [← mulD, addN, mul_zero])
theorem neg_add_distrib (a b : F) : -(a + b) = -a + -b :=
  (neg_unique (by rw [addA, add_left_comm b, addN, add0, addN])).symm
/-! Lemmas consumed by the normaliser. A sum is `t₁ + (t₂ + … + 𝟘)`, a term is a monomial or its
negative, and a monomial is `a₁ * (a₂ * … * 𝟙)`. -/
theorem nf_atom (x : F) : x = x * 𝟙 + 𝟘 := by rw [mul1, add0]
theorem nf_one : (𝟙 : F) = 𝟙 + 𝟘 := (add0 _).symm
theorem ins_pn (m U : F) : m + (-m + U) = U := by rw [← addA, addN, zero_add]
theorem ins_np (m U : F) : -m + (m + U) = U := by rw [← addA, neg_add, zero_add]
theorem ins_step {t u U U' : F} (p : t + U = U') : t + (u + U) = u + U' := by
  rw [add_left_comm, p]
theorem add_step {t S T R R' : F} (p : S + T = R) (q : t + R = R') : t + S + T = R' := by
  rw [addA, p, q]
theorem mon_step {a m n r r' : F} (p : m * n = r) (q : a * r = r') : a * m * n = r' := by
  rw [mulA, p, q]
theorem atom_step {a b n r : F} (p : a * n = r) : a * (b * n) = b * r := by
  rw [mul_left_comm, p]
theorem tm_np {m n r : F} (p : m * n = r) : -m * n = -r := by rw [neg_mul, p]
theorem tm_pn {m n r : F} (p : m * n = r) : m * -n = -r := by rw [mul_neg, p]
theorem tm_nn {m n r : F} (p : m * n = r) : -m * -n = r := by rw [neg_mul, mul_neg, neg_neg, p]
theorem ts_step {t u U v R R' : F} (p : t * u = v) (q : t * U = R) (s : v + R = R') :
    t * (u + U) = R' := by rw [mulD, p, q, s]
theorem ss_step {t S T A B C : F} (p : t * T = A) (q : S * T = B) (r : A + B = C) :
    (t + S) * T = C := by rw [add_mul, p, q, r]
theorem ng_step {t t' S S' : F} (p : -t = t') (q : -S = S') : -(t + S) = t' + S' := by
  rw [neg_add_distrib, p, q]
theorem top_add {a b A B C : F} (pa : a = A) (pb : b = B) (q : A + B = C) : a + b = C := by
  rw [pa, pb, q]
theorem top_mul {a b A B C : F} (pa : a = A) (pb : b = B) (q : A * B = C) : a * b = C := by
  rw [pa, pb, q]
theorem top_neg {a A C : F} (pa : a = A) (q : -A = C) : -a = C := by rw [pa, q]

end Base

namespace RingNF
open Lean Meta Elab Tactic

structure Tm where
  neg : Bool
  mon : List Nat
  deriving BEq, Inhabited

structure Env where
  F : Expr
  inst : Expr
  zero : Expr
  one : Expr

abbrev M := ReaderT Env (StateT (Array Expr) MetaM)

def atomIdx (e : Expr) : M Nat := do
  let as ← get
  for i in [0:as.size] do
    if as[i]! == e then return i
  set (as.push e)
  return as.size

def mkAdd (a b : Expr) : M Expr := mkAppM ``HAdd.hAdd #[a, b]
def mkMul (a b : Expr) : M Expr := mkAppM ``HMul.hMul #[a, b]
def mkNeg (a : Expr) : M Expr := mkAppM ``Neg.neg #[a]

def monE : List Nat → M Expr
  | [] => return (← read).one
  | a :: m => do mkMul (← get)[a]! (← monE m)

def tmE (t : Tm) : M Expr := do
  let m ← monE t.mon
  if t.neg then mkNeg m else return m

def sumE : List Tm → M Expr
  | [] => return (← read).zero
  | t :: S => do mkAdd (← tmE t) (← sumE S)

def monLe : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: m, b :: n => a < b || (a == b && monLe m n)

/-- `t + S = S'` -/
partial def ins (t : Tm) (S : List Tm) : M (List Tm × Expr) := do
  match S with
  | [] => return ([t], ← mkEqRefl (← sumE [t]))
  | u :: U =>
    if t.mon == u.mon && t.neg != u.neg then
      let m ← monE t.mon
      let Ue ← sumE U
      return (U, ← mkAppM (if t.neg then ``Base.ins_np else ``Base.ins_pn) #[m, Ue])
    else if monLe t.mon u.mon then
      return (t :: S, ← mkEqRefl (← sumE (t :: S)))
    else
      let (U', p) ← ins t U
      return (u :: U', ← mkAppOptM ``Base.ins_step #[none, none, none, ← tmE u, none, none, p])

/-- `S + T = R` -/
partial def addS (S T : List Tm) : M (List Tm × Expr) := do
  match S with
  | [] => return (T, ← mkAppM ``Base.zero_add #[← sumE T])
  | t :: S' =>
    let (R, p) ← addS S' T
    let (R', q) ← ins t R
    return (R', ← mkAppM ``Base.add_step #[p, q])

/-- `a * n = n'` for an atom `a` -/
partial def insAtom (a : Nat) (n : List Nat) : M (List Nat × Expr) := do
  match n with
  | [] => return ([a], ← mkEqRefl (← monE [a]))
  | b :: n' =>
    if a ≤ b then return (a :: n, ← mkEqRefl (← monE (a :: n)))
    else
      let (r, p) ← insAtom a n'
      return (b :: r, ← mkAppOptM ``Base.atom_step #[none, none, none, (← get)[b]!, none, none, p])

/-- `m * n = r` -/
partial def mulMon (m n : List Nat) : M (List Nat × Expr) := do
  match m with
  | [] => return (n, ← mkAppM ``Base.one_mul #[← monE n])
  | a :: m' =>
    let (r, p) ← mulMon m' n
    let (r', q) ← insAtom a r
    return (r', ← mkAppM ``Base.mon_step #[p, q])

/-- `t * u = v` -/
def mulTm (t u : Tm) : M (Tm × Expr) := do
  let (r, p) ← mulMon t.mon u.mon
  match t.neg, u.neg with
  | false, false => return (⟨false, r⟩, p)
  | true, false => return (⟨true, r⟩, ← mkAppM ``Base.tm_np #[p])
  | false, true => return (⟨true, r⟩, ← mkAppM ``Base.tm_pn #[p])
  | true, true => return (⟨false, r⟩, ← mkAppM ``Base.tm_nn #[p])

/-- `t * T = R` -/
partial def mulTS (t : Tm) (T : List Tm) : M (List Tm × Expr) := do
  match T with
  | [] => return ([], ← mkAppM ``Base.mul_zero #[← tmE t])
  | u :: U =>
    let (v, p) ← mulTm t u
    let (R, q) ← mulTS t U
    let (R', s) ← ins v R
    return (R', ← mkAppM ``Base.ts_step #[p, q, s])

/-- `S * T = C` -/
partial def mulS (S T : List Tm) : M (List Tm × Expr) := do
  match S with
  | [] => return ([], ← mkAppM ``Base.zero_mul #[← sumE T])
  | t :: S' =>
    let (A, p) ← mulTS t T
    let (B, q) ← mulS S' T
    let (C, r) ← addS A B
    return (C, ← mkAppM ``Base.ss_step #[p, q, r])

/-- `-S = S'` -/
partial def negS (S : List Tm) : M (List Tm × Expr) := do
  match S with
  | [] => return ([], ← mkAppOptM ``Base.neg_zero #[(← read).F, (← read).inst])
  | t :: S' =>
    let (R, q) ← negS S'
    let m ← monE t.mon
    let p ← if t.neg then mkAppM ``Base.neg_neg #[m] else mkEqRefl (← mkNeg m)
    return (⟨!t.neg, t.mon⟩ :: R, ← mkAppM ``Base.ng_step #[p, q])

/-- Reduce a projection of an explicit pair. -/
partial def red (e : Expr) : Expr :=
  if e.isAppOfArity ``Prod.fst 3 && (red (e.getArg! 2)).isAppOfArity ``Prod.mk 4 then
    red ((red (e.getArg! 2)).getArg! 2)
  else if e.isAppOfArity ``Prod.snd 3 && (red (e.getArg! 2)).isAppOfArity ``Prod.mk 4 then
    red ((red (e.getArg! 2)).getArg! 3)
  else e

/-- `e = sumE S` -/
partial def norm (e : Expr) : M (List Tm × Expr) := do
  let e := red (← instantiateMVars e)
  if e.isAppOfArity ``HAdd.hAdd 6 then
    let (A, pa) ← norm (e.getArg! 4)
    let (B, pb) ← norm (e.getArg! 5)
    let (C, q) ← addS A B
    return (C, ← mkAppM ``Base.top_add #[pa, pb, q])
  else if e.isAppOfArity ``HMul.hMul 6 then
    let (A, pa) ← norm (e.getArg! 4)
    let (B, pb) ← norm (e.getArg! 5)
    let (C, q) ← mulS A B
    return (C, ← mkAppM ``Base.top_mul #[pa, pb, q])
  else if e.isAppOfArity ``Neg.neg 3 then
    let (A, pa) ← norm (e.getArg! 2)
    let (C, q) ← negS A
    return (C, ← mkAppM ``Base.top_neg #[pa, q])
  else if e.isAppOfArity ``Base.zero 2 then
    return ([], ← mkEqRefl e)
  else if e.isAppOfArity ``Base.one 2 then
    return ([⟨false, []⟩], ← mkAppOptM ``Base.nf_one #[(← read).F, (← read).inst])
  else atom e
where
  atom (e : Expr) : M (List Tm × Expr) := do
    let i ← atomIdx e
    return ([⟨false, [i]⟩], ← mkAppM ``Base.nf_atom #[e])

/-- Close `a = b` when both sides have the same normal form under the ring laws.
The listed constants are unfolded first, and projections of explicit pairs are reduced. -/
syntax "bring_nf" (" [" ident,* "]")? : tactic
elab_rules : tactic
  | `(tactic| bring_nf $[[$ids,*]]?) => withMainContext do
    let names ← match ids with
      | some ids => ids.getElems.mapM fun i => realizeGlobalConstNoOverloadWithInfo i
      | none => pure #[]
    let g ← getMainGoal
    let tgt ← whnfR (← instantiateMVars (← g.getType))
    let some (F, lhs, rhs) := tgt.eq? | throwError "bring_nf: goal is not an equality"
    let lhs ← deltaExpand lhs (fun n => names.contains n)
    let rhs ← deltaExpand rhs (fun n => names.contains n)
    let zero ← mkAppOptM ``Base.zero #[F, none]
    let one ← mkAppOptM ``Base.one #[F, none]
    let run : M Expr := do
      let (A, pa) ← norm lhs
      let (B, pb) ← norm rhs
      unless A == B do
        throwError "bring_nf: normal forms differ\n{← sumE A}\n{← sumE B}"
      mkEqTrans pa (← mkEqSymm pb)
    let (p, _) ← (run.run ⟨F, zero.appArg!, zero, one⟩).run #[]
    g.assign p

end RingNF


open Base

class Roots (F : Type) [Base F] where
  find : ∀ a : F, {r : F // r * r = a} ⊕ PLift (∀ r : F, r * r ≠ a)

structure Emb (F G : Type) [Base F] [Base G] where
  send : F → G
  inj : ∀ {x y}, send x = send y → x = y
  zero : send 𝟘 = 𝟘
  one : send 𝟙 = 𝟙
  add : ∀ x y, send (x + y) = send x + send y
  mul : ∀ x y, send (x * y) = send x * send y
  neg : ∀ x, send (-x) = -send x
  inv : ∀ x, send (Base.inv x) = Base.inv (send x)

end Concise.FieldModel
