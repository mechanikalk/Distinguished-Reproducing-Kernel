import Lean

/-! A field with an involution, decidable equality, an anisotropic norm and norm closure.
The laws are explicit fields. Nothing here uses numerals, `simp` or library algebra, so the
proofs are checked against the stated laws alone. `fring` is a proof-producing normaliser:
it emits applications of the lemmas below and never appeals to reflection. -/

namespace Concise.ClaudeModel

class Fld (F : Type) where
  zero : F
  one : F
  add : F → F → F
  mul : F → F → F
  neg : F → F
  inv : F → F
  conj : F → F
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  add_zero : ∀ a, add a zero = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  mul_one : ∀ a, mul a one = a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv : ∀ a, a ≠ zero → mul a (inv a) = one
  conj_add : ∀ a b, conj (add a b) = add (conj a) (conj b)
  conj_mul : ∀ a b, conj (mul a b) = mul (conj a) (conj b)
  conj_conj : ∀ a, conj (conj a) = a
  one_ne_zero : one ≠ zero
  dec : ∀ a b : F, a = b ∨ a ≠ b
  aniso : ∀ a b, add (mul a (conj a)) (mul b (conj b)) = zero → a = zero ∧ b = zero
  pyth : ∀ a b, ∃ t, mul t (conj t) = add (mul a (conj a)) (mul b (conj b))

namespace Fld
variable {F : Type} [Fld F]

instance : Add F := ⟨Fld.add⟩
instance : Mul F := ⟨Fld.mul⟩
instance : Neg F := ⟨Fld.neg⟩
notation "𝟘" => Fld.zero
notation "𝟙" => Fld.one
postfix:max "†" => Fld.conj

theorem addA (a b c : F) : a + b + c = a + (b + c) := Fld.add_assoc a b c
theorem addC (a b : F) : a + b = b + a := Fld.add_comm a b
theorem add0 (a : F) : a + 𝟘 = a := Fld.add_zero a
theorem addN (a : F) : a + -a = 𝟘 := Fld.add_neg a
theorem mulA (a b c : F) : a * b * c = a * (b * c) := Fld.mul_assoc a b c
theorem mulC (a b : F) : a * b = b * a := Fld.mul_comm a b
theorem mul1 (a : F) : a * 𝟙 = a := Fld.mul_one a
theorem mulD (a b c : F) : a * (b + c) = a * b + a * c := Fld.mul_add a b c
theorem mulI {a : F} (h : a ≠ 𝟘) : a * Fld.inv a = 𝟙 := Fld.mul_inv a h
theorem cjA (a b : F) : (a + b)† = a† + b† := Fld.conj_add a b
theorem cjM (a b : F) : (a * b)† = a† * b† := Fld.conj_mul a b
theorem cjJ (a : F) : a†† = a := Fld.conj_conj a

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
theorem cj0 : (𝟘 : F)† = 𝟘 := by
  have k : (𝟘 : F)† + 𝟘† = 𝟘† + 𝟘 := by rw [← cjA, add0, add0]
  exact add_cancel k
theorem cjN (a : F) : (-a)† = -a† :=
  neg_unique (by rw [← cjA, addN, cj0])
theorem cj1 : (𝟙 : F)† = 𝟙 := by
  have k : (𝟙 : F)†† = (𝟙† * 𝟙)† := by rw [mul1]
  rw [cjM, cjJ, one_mul] at k
  exact k.symm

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

end Fld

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
      return (U, ← mkAppM (if t.neg then ``Fld.ins_np else ``Fld.ins_pn) #[m, Ue])
    else if monLe t.mon u.mon then
      return (t :: S, ← mkEqRefl (← sumE (t :: S)))
    else
      let (U', p) ← ins t U
      return (u :: U', ← mkAppOptM ``Fld.ins_step #[none, none, none, ← tmE u, none, none, p])

/-- `S + T = R` -/
partial def addS (S T : List Tm) : M (List Tm × Expr) := do
  match S with
  | [] => return (T, ← mkAppM ``Fld.zero_add #[← sumE T])
  | t :: S' =>
    let (R, p) ← addS S' T
    let (R', q) ← ins t R
    return (R', ← mkAppM ``Fld.add_step #[p, q])

/-- `a * n = n'` for an atom `a` -/
partial def insAtom (a : Nat) (n : List Nat) : M (List Nat × Expr) := do
  match n with
  | [] => return ([a], ← mkEqRefl (← monE [a]))
  | b :: n' =>
    if a ≤ b then return (a :: n, ← mkEqRefl (← monE (a :: n)))
    else
      let (r, p) ← insAtom a n'
      return (b :: r, ← mkAppOptM ``Fld.atom_step #[none, none, none, (← get)[b]!, none, none, p])

/-- `m * n = r` -/
partial def mulMon (m n : List Nat) : M (List Nat × Expr) := do
  match m with
  | [] => return (n, ← mkAppM ``Fld.one_mul #[← monE n])
  | a :: m' =>
    let (r, p) ← mulMon m' n
    let (r', q) ← insAtom a r
    return (r', ← mkAppM ``Fld.mon_step #[p, q])

/-- `t * u = v` -/
def mulTm (t u : Tm) : M (Tm × Expr) := do
  let (r, p) ← mulMon t.mon u.mon
  match t.neg, u.neg with
  | false, false => return (⟨false, r⟩, p)
  | true, false => return (⟨true, r⟩, ← mkAppM ``Fld.tm_np #[p])
  | false, true => return (⟨true, r⟩, ← mkAppM ``Fld.tm_pn #[p])
  | true, true => return (⟨false, r⟩, ← mkAppM ``Fld.tm_nn #[p])

/-- `t * T = R` -/
partial def mulTS (t : Tm) (T : List Tm) : M (List Tm × Expr) := do
  match T with
  | [] => return ([], ← mkAppM ``Fld.mul_zero #[← tmE t])
  | u :: U =>
    let (v, p) ← mulTm t u
    let (R, q) ← mulTS t U
    let (R', s) ← ins v R
    return (R', ← mkAppM ``Fld.ts_step #[p, q, s])

/-- `S * T = C` -/
partial def mulS (S T : List Tm) : M (List Tm × Expr) := do
  match S with
  | [] => return ([], ← mkAppM ``Fld.zero_mul #[← sumE T])
  | t :: S' =>
    let (A, p) ← mulTS t T
    let (B, q) ← mulS S' T
    let (C, r) ← addS A B
    return (C, ← mkAppM ``Fld.ss_step #[p, q, r])

/-- `-S = S'` -/
partial def negS (S : List Tm) : M (List Tm × Expr) := do
  match S with
  | [] => return ([], ← mkAppOptM ``Fld.neg_zero #[(← read).F, (← read).inst])
  | t :: S' =>
    let (R, q) ← negS S'
    let m ← monE t.mon
    let p ← if t.neg then mkAppM ``Fld.neg_neg #[m] else mkEqRefl (← mkNeg m)
    return (⟨!t.neg, t.mon⟩ :: R, ← mkAppM ``Fld.ng_step #[p, q])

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
    return (C, ← mkAppM ``Fld.top_add #[pa, pb, q])
  else if e.isAppOfArity ``HMul.hMul 6 then
    let (A, pa) ← norm (e.getArg! 4)
    let (B, pb) ← norm (e.getArg! 5)
    let (C, q) ← mulS A B
    return (C, ← mkAppM ``Fld.top_mul #[pa, pb, q])
  else if e.isAppOfArity ``Neg.neg 3 then
    let (A, pa) ← norm (e.getArg! 2)
    let (C, q) ← negS A
    return (C, ← mkAppM ``Fld.top_neg #[pa, q])
  else if e.isAppOfArity ``Fld.zero 2 then
    return ([], ← mkEqRefl e)
  else if e.isAppOfArity ``Fld.one 2 then
    return ([⟨false, []⟩], ← mkAppOptM ``Fld.nf_one #[(← read).F, (← read).inst])
  else if e.isAppOfArity ``Fld.conj 3 then
    let a := red (e.getArg! 2)
    let step (lem : Name) (args : Array Expr) : M (List Tm × Expr) := do
      let p ← mkAppM lem args
      let some (_, _, rhs) := (← inferType p).eq? | throwError "fring: bad lemma"
      let (S, q) ← norm rhs
      return (S, ← mkEqTrans p q)
    if a.isAppOfArity ``HAdd.hAdd 6 then step ``Fld.cjA #[a.getArg! 4, a.getArg! 5]
    else if a.isAppOfArity ``HMul.hMul 6 then step ``Fld.cjM #[a.getArg! 4, a.getArg! 5]
    else if a.isAppOfArity ``Neg.neg 3 then step ``Fld.cjN #[a.getArg! 2]
    else if a.isAppOfArity ``Fld.conj 3 then step ``Fld.cjJ #[a.getArg! 2]
    else if a.isAppOfArity ``Fld.zero 2 then
      return ([], ← mkAppOptM ``Fld.cj0 #[(← read).F, (← read).inst])
    else if a.isAppOfArity ``Fld.one 2 then
      let p ← mkAppOptM ``Fld.cj1 #[(← read).F, (← read).inst]
      return ([⟨false, []⟩], ← mkEqTrans p (← mkAppOptM ``Fld.nf_one #[(← read).F, (← read).inst]))
    else atom (← mkAppM ``Fld.conj #[a])
  else atom e
where
  atom (e : Expr) : M (List Tm × Expr) := do
    let i ← atomIdx e
    return ([⟨false, [i]⟩], ← mkAppM ``Fld.nf_atom #[e])

/-- Close `a = b` when both sides have the same normal form under the ring and conjugation laws.
The listed constants are unfolded first, and projections of explicit pairs are reduced. -/
syntax "fring" (" [" ident,* "]")? : tactic
elab_rules : tactic
  | `(tactic| fring $[[$ids,*]]?) => withMainContext do
    let names ← match ids with
      | some ids => ids.getElems.mapM fun i => realizeGlobalConstNoOverloadWithInfo i
      | none => pure #[]
    let g ← getMainGoal
    let tgt ← whnfR (← instantiateMVars (← g.getType))
    let some (F, lhs, rhs) := tgt.eq? | throwError "fring: goal is not an equality"
    let lhs ← deltaExpand lhs (fun n => names.contains n)
    let rhs ← deltaExpand rhs (fun n => names.contains n)
    let zero ← mkAppOptM ``Fld.zero #[F, none]
    let one ← mkAppOptM ``Fld.one #[F, none]
    let run : M Expr := do
      let (A, pa) ← norm lhs
      let (B, pb) ← norm rhs
      unless A == B do
        throwError "fring: normal forms differ\n{← sumE A}\n{← sumE B}"
      mkEqTrans pa (← mkEqSymm pb)
    let (p, _) ← (run.run ⟨F, zero.appArg!, zero, one⟩).run #[]
    g.assign p

end RingNF

section Tests
open Fld
variable {F : Type} [Fld F]
example (a b c : F) : a * (b + c) = c * a + b * a := by fring
example (a b : F) : (a + b) * (a + -b) = a * a + -(b * b) := by fring
example (a b : F) : (a * b†)† = b * a† := by fring
example (a : F) : (𝟙 + a) * (𝟙 + a) = 𝟙 + a + a + a * a := by fring
theorem fring_probe (a b c d : F) :
    (a * a† + b * b†) * (c * c† + d * d†) =
      (a * c† + b * d†) * (a * c† + b * d†)† + (a * d + -(b * c)) * (a * d + -(b * c))† := by
  fring
#print axioms fring_probe
end Tests

end Concise.ClaudeModel
