import ModelBase
import Lean.Elab.Tactic.Basic
import Lean.Meta.Tactic.Delta

/-! The tactic `bring_nf` constructs proofs from the ring laws of `Base`. -/

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.FieldModel.RingNF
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

end Concise.FieldModel.RingNF
