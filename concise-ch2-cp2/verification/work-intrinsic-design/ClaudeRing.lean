import ClaudeField

/-! A faster form of the `fring` normaliser. It emits the same lemma applications, but supplies
every argument explicitly and keeps the expression of each partial sum, so that no step infers a
type or rebuilds a sum. The proofs it produces are ordinary terms over the lemmas of `Fld`. -/

namespace Concise.ClaudeModel.RingFast
open Lean Meta Elab Tactic

structure Tm where
  neg : Bool
  mon : List Nat
  me : Expr
  te : Expr
  deriving Inhabited

inductive Sm where
  | nil (e : Expr)
  | cons (t : Tm) (tail : Sm) (e : Expr)
  deriving Inhabited

def Sm.e : Sm → Expr
  | .nil e => e
  | .cons _ _ e => e

def Sm.key : Sm → List (Bool × List Nat)
  | .nil _ => []
  | .cons t s _ => (t.neg, t.mon) :: s.key

structure Env where
  F : Expr
  inst : Expr
  zero : Expr
  one : Expr
  addF : Expr
  mulF : Expr
  negF : Expr

abbrev M := ReaderT Env (StateT (Array Expr) MetaM)

def atomIdx (e : Expr) : M Nat := do
  let as ← get
  for i in [0:as.size] do
    if as[i]! == e then return i
  set (as.push e)
  return as.size

def mkAdd (a b : Expr) : M Expr := return mkApp2 (← read).addF a b
def mkMul (a b : Expr) : M Expr := return mkApp2 (← read).mulF a b
def mkNeg (a : Expr) : M Expr := return mkApp (← read).negF a
def lem (n : Name) (args : Array Expr) : M Expr := do
  let r ← read
  return mkAppN (mkConst n) (#[r.F, r.inst] ++ args)
def refl (e : Expr) : M Expr := return mkApp2 (mkConst ``Eq.refl [levelOne]) (← read).F e

def monE : List Nat → M Expr
  | [] => return (← read).one
  | a :: m => do mkMul (← get)[a]! (← monE m)

def mkTm (neg : Bool) (mon : List Nat) (me : Expr) : M Tm := do
  let te ← if neg then mkNeg me else pure me
  return ⟨neg, mon, me, te⟩

def cons (t : Tm) (s : Sm) : M Sm := return .cons t s (← mkAdd t.te s.e)

def monLe : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: m, b :: n => a < b || (a == b && monLe m n)

/-- `t + S = S'` -/
partial def ins (t : Tm) (S : Sm) : M (Sm × Expr) := do
  match S with
  | .nil _ =>
    let S' ← cons t S
    return (S', ← refl S'.e)
  | .cons u U _ =>
    if t.mon == u.mon && t.neg != u.neg then
      return (U, ← lem (if t.neg then ``Fld.ins_np else ``Fld.ins_pn) #[t.me, U.e])
    else if monLe t.mon u.mon then
      let S' ← cons t S
      return (S', ← refl S'.e)
    else
      let (U', p) ← ins t U
      return (← cons u U', ← lem ``Fld.ins_step #[t.te, u.te, U.e, U'.e, p])

/-- `S + T = R` -/
partial def addS (S T : Sm) : M (Sm × Expr) := do
  match S with
  | .nil _ => return (T, ← lem ``Fld.zero_add #[T.e])
  | .cons t S' _ =>
    let (R, p) ← addS S' T
    let (R', q) ← ins t R
    return (R', ← lem ``Fld.add_step #[t.te, S'.e, T.e, R.e, R'.e, p, q])

/-- `a * n = n'` for an atom `a` -/
partial def insAtom (a : Nat) (n : List Nat) (ne : Expr) : M (List Nat × Expr × Expr) := do
  let ae := (← get)[a]!
  match n with
  | [] =>
    let r ← mkMul ae ne
    return ([a], r, ← refl r)
  | b :: n' =>
    if a ≤ b then
      let r ← mkMul ae ne
      return (a :: n, r, ← refl r)
    else
      let n'e ← monE n'
      let be := (← get)[b]!
      let (r, re, p) ← insAtom a n' n'e
      return (b :: r, ← mkMul be re, ← lem ``Fld.atom_step #[ae, be, n'e, re, p])

/-- `m * n = r` -/
partial def mulMon (m : List Nat) (n : List Nat) (ne : Expr) : M (List Nat × Expr × Expr) := do
  match m with
  | [] => return (n, ne, ← lem ``Fld.one_mul #[ne])
  | a :: m' =>
    let m'e ← monE m'
    let (r, re, p) ← mulMon m' n ne
    let (r', re', q) ← insAtom a r re
    return (r', re', ← lem ``Fld.mon_step #[(← get)[a]!, m'e, ne, re, re', p, q])

/-- `t * u = v` -/
def mulTm (t u : Tm) : M (Tm × Expr) := do
  let (r, re, p) ← mulMon t.mon u.mon u.me
  match t.neg, u.neg with
  | false, false => return (← mkTm false r re, p)
  | true, false => return (← mkTm true r re, ← lem ``Fld.tm_np #[t.me, u.me, re, p])
  | false, true => return (← mkTm true r re, ← lem ``Fld.tm_pn #[t.me, u.me, re, p])
  | true, true => return (← mkTm false r re, ← lem ``Fld.tm_nn #[t.me, u.me, re, p])

/-- `t * T = R` -/
partial def mulTS (t : Tm) (T : Sm) : M (Sm × Expr) := do
  match T with
  | .nil e => return (.nil e, ← lem ``Fld.mul_zero #[t.te])
  | .cons u U _ =>
    let (v, p) ← mulTm t u
    let (R, q) ← mulTS t U
    let (R', s) ← ins v R
    return (R', ← lem ``Fld.ts_step #[t.te, u.te, U.e, v.te, R.e, R'.e, p, q, s])

/-- `S * T = C` -/
partial def mulS (S T : Sm) : M (Sm × Expr) := do
  match S with
  | .nil e => return (.nil e, ← lem ``Fld.zero_mul #[T.e])
  | .cons t S' _ =>
    let (A, p) ← mulTS t T
    let (B, q) ← mulS S' T
    let (C, r) ← addS A B
    return (C, ← lem ``Fld.ss_step #[t.te, S'.e, T.e, A.e, B.e, C.e, p, q, r])

/-- `-S = S'` -/
partial def negS (S : Sm) : M (Sm × Expr) := do
  match S with
  | .nil e => return (.nil e, ← lem ``Fld.neg_zero #[])
  | .cons t S' _ =>
    let (R, q) ← negS S'
    let t' ← mkTm (!t.neg) t.mon t.me
    let p ← if t.neg then lem ``Fld.neg_neg #[t.me] else refl t'.te
    return (← cons t' R, ← lem ``Fld.ng_step #[t.te, t'.te, S'.e, R.e, p, q])

partial def red (e : Expr) : Expr :=
  if e.isAppOfArity ``Prod.fst 3 && (red (e.getArg! 2)).isAppOfArity ``Prod.mk 4 then
    red ((red (e.getArg! 2)).getArg! 2)
  else if e.isAppOfArity ``Prod.snd 3 && (red (e.getArg! 2)).isAppOfArity ``Prod.mk 4 then
    red ((red (e.getArg! 2)).getArg! 3)
  else e

/-- `e = S` -/
partial def norm (e : Expr) : M (Sm × Expr) := do
  let e := red (← instantiateMVars e)
  let env ← read
  if e.isAppOfArity ``HAdd.hAdd 6 then
    let a := e.getArg! 4
    let b := e.getArg! 5
    let (A, pa) ← norm a
    let (B, pb) ← norm b
    let (C, q) ← addS A B
    return (C, ← lem ``Fld.top_add #[a, b, A.e, B.e, C.e, pa, pb, q])
  else if e.isAppOfArity ``HMul.hMul 6 then
    let a := e.getArg! 4
    let b := e.getArg! 5
    let (A, pa) ← norm a
    let (B, pb) ← norm b
    let (C, q) ← mulS A B
    return (C, ← lem ``Fld.top_mul #[a, b, A.e, B.e, C.e, pa, pb, q])
  else if e.isAppOfArity ``Neg.neg 3 then
    let a := e.getArg! 2
    let (A, pa) ← norm a
    let (C, q) ← negS A
    return (C, ← lem ``Fld.top_neg #[a, A.e, C.e, pa, q])
  else if e.isAppOfArity ``Fld.zero 2 then
    return (.nil env.zero, ← refl env.zero)
  else if e.isAppOfArity ``Fld.one 2 then
    return (← one, ← lem ``Fld.nf_one #[])
  else if e.isAppOfArity ``Fld.conj 3 then
    let a := red (e.getArg! 2)
    let step (p : Expr) (rhs : Expr) : M (Sm × Expr) := do
      let (S, q) ← norm rhs
      return (S, ← mkEqTrans p q)
    let cj (x : Expr) : Expr := mkApp3 (mkConst ``Fld.conj) env.F env.inst x
    if a.isAppOfArity ``HAdd.hAdd 6 then
      let x := a.getArg! 4
      let y := a.getArg! 5
      step (← lem ``Fld.cjA #[x, y]) (← mkAdd (cj x) (cj y))
    else if a.isAppOfArity ``HMul.hMul 6 then
      let x := a.getArg! 4
      let y := a.getArg! 5
      step (← lem ``Fld.cjM #[x, y]) (← mkMul (cj x) (cj y))
    else if a.isAppOfArity ``Neg.neg 3 then
      let x := a.getArg! 2
      step (← lem ``Fld.cjN #[x]) (← mkNeg (cj x))
    else if a.isAppOfArity ``Fld.conj 3 then
      let x := a.getArg! 2
      step (← lem ``Fld.cjJ #[x]) x
    else if a.isAppOfArity ``Fld.zero 2 then
      return (.nil env.zero, ← lem ``Fld.cj0 #[])
    else if a.isAppOfArity ``Fld.one 2 then
      return (← one, ← mkEqTrans (← lem ``Fld.cj1 #[]) (← lem ``Fld.nf_one #[]))
    else atom (cj a)
  else atom e
where
  one : M Sm := do
    let env ← read
    cons (← mkTm false [] env.one) (.nil env.zero)
  atom (e : Expr) : M (Sm × Expr) := do
    let i ← atomIdx e
    let env ← read
    let t ← mkTm false [i] (← mkMul e env.one)
    return (← cons t (.nil env.zero), ← lem ``Fld.nf_atom #[e])

/-- Close `a = b` when both sides have the same normal form under the ring and conjugation laws.
The listed constants are unfolded first, and projections of explicit pairs are reduced. -/
syntax "xring" (" [" ident,* "]")? : tactic
elab_rules : tactic
  | `(tactic| xring $[[$ids,*]]?) => withMainContext do
    let names ← match ids with
      | some ids => ids.getElems.mapM fun i => realizeGlobalConstNoOverloadWithInfo i
      | none => pure #[]
    let g ← getMainGoal
    let tgt ← whnfR (← instantiateMVars (← g.getType))
    let some (F, lhs, rhs) := tgt.eq? | throwError "xring: goal is not an equality"
    let lhs ← Core.betaReduce (← deltaExpand lhs (fun n => names.contains n))
    let rhs ← Core.betaReduce (← deltaExpand rhs (fun n => names.contains n))
    let zero ← mkAppOptM ``Fld.zero #[F, none]
    let one ← mkAppOptM ``Fld.one #[F, none]
    let addF := (← mkAppM ``HAdd.hAdd #[zero, zero]).appFn!.appFn!
    let mulF := (← mkAppM ``HMul.hMul #[zero, zero]).appFn!.appFn!
    let negF := (← mkAppM ``Neg.neg #[zero]).appFn!
    let run : M Expr := do
      let (A, pa) ← norm lhs
      let (B, pb) ← norm rhs
      unless A.key == B.key do
        throwError "xring: normal forms differ\n{A.e}\n{B.e}"
      mkEqTrans pa (← mkEqSymm pb)
    let (p, _) ← (run.run ⟨F, zero.appArg!, zero, one, addF, mulF, negF⟩).run #[]
    g.assign p

end Concise.ClaudeModel.RingFast

namespace Concise.ClaudeModel
open Fld
variable {F : Type} [Fld F]
theorem xring_probe (a b c d : F) :
    (a * a† + b * b†) * (c * c† + d * d†) =
      (a * c† + b * d†) * (a * c† + b * d†)† + (a * d + -(b * c)) * (a * d + -(b * c))† := by
  xring
#print axioms xring_probe
end Concise.ClaudeModel
