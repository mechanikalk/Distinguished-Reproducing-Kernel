import NativeJointSyntax

/-! Intrinsic typing and raw elaboration. Successful elaboration certifies only
formation; this module contains no proof-acceptance rule. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
namespace Concise.NativeJointElaboration
open NativeJointSyntax

deriving instance DecidableEq for Ty
instance : LawfulBEq Ty where
  rfl := by
    intro a
    induction a <;> simp_all [BEq.beq, instBEqTy.beq]
  eq_of_beq := by
    intro a b
    induction a generalizing b <;> cases b <;> simp_all [BEq.beq, instBEqTy.beq]
    all_goals
      intros
      congr 1 <;> solve_by_elim

inductive Var : List Ty → Ty → Type where
  | zero : Var (a :: Γ) a
  | succ : Var Γ a → Var (b :: Γ) a

inductive TypedTerm : List Ty → Ty → Type where
  | bound : Var Γ a → TypedTerm Γ a
  | zero : TypedTerm Γ .scalar
  | one : TypedTerm Γ .scalar
  | boolean : Bool → TypedTerm Γ .boolean
  | neg : TypedTerm Γ .scalar → TypedTerm Γ .scalar
  | add : TypedTerm Γ .scalar → TypedTerm Γ .scalar → TypedTerm Γ .scalar
  | mul : TypedTerm Γ .scalar → TypedTerm Γ .scalar → TypedTerm Γ .scalar
  | inv : TypedTerm Γ .scalar → TypedTerm Γ .scalar
  | star : TypedTerm Γ .scalar → TypedTerm Γ .scalar
  | pair : TypedTerm Γ a → TypedTerm Γ b → TypedTerm Γ (.prod a b)
  | fst : TypedTerm Γ (.prod a b) → TypedTerm Γ a
  | snd : TypedTerm Γ (.prod a b) → TypedTerm Γ b
  | lam : TypedTerm (a :: Γ) b → TypedTerm Γ (.arrow a b)
  | app : TypedTerm Γ (.arrow a b) → TypedTerm Γ a → TypedTerm Γ b
  | nil : TypedTerm Γ (.list a)
  | cons : TypedTerm Γ a → TypedTerm Γ (.list a) → TypedTerm Γ (.list a)
  | map : TypedTerm Γ (.list a) → TypedTerm (a :: Γ) b → TypedTerm Γ (.list b)
  | sum : TypedTerm Γ (.list a) → TypedTerm (a :: Γ) .scalar → TypedTerm Γ .scalar
  | ite : TypedTerm Γ .boolean → TypedTerm Γ a → TypedTerm Γ a → TypedTerm Γ a

inductive TypedFormula : List Ty → Type where
  | truth : TypedFormula Γ
  | falsity : TypedFormula Γ
  | eq : TypedTerm Γ a → TypedTerm Γ a → TypedFormula Γ
  | conj : TypedFormula Γ → TypedFormula Γ → TypedFormula Γ
  | imp : TypedFormula Γ → TypedFormula Γ → TypedFormula Γ
  | all : (a : Ty) → TypedFormula (a :: Γ) → TypedFormula Γ
  | ex : (a : Ty) → TypedFormula (a :: Γ) → TypedFormula Γ

def Var.index : Var Γ a → Nat
  | .zero => 0
  | .succ v => v.index + 1

def eraseTerm : TypedTerm Γ a → Term
  | .bound v => .bound v.index
  | .zero => .zero
  | .one => .one
  | .boolean b => .boolean b
  | .neg t => .neg (eraseTerm t)
  | .add a b => .add (eraseTerm a) (eraseTerm b)
  | .mul a b => .mul (eraseTerm a) (eraseTerm b)
  | .inv t => .inv (eraseTerm t)
  | .star t => .star (eraseTerm t)
  | .pair a b => .pair (eraseTerm a) (eraseTerm b)
  | .fst t => .fst (eraseTerm t)
  | .snd t => .snd (eraseTerm t)
  | .lam (a := a) t => .lam a (eraseTerm t)
  | .app f t => .app (eraseTerm f) (eraseTerm t)
  | .nil (a := a) => .nil a
  | .cons a xs => .cons (eraseTerm a) (eraseTerm xs)
  | .map xs body => .map (eraseTerm xs) (eraseTerm body)
  | .sum xs body => .sum (eraseTerm xs) (eraseTerm body)
  | .ite c a b => .ite (eraseTerm c) (eraseTerm a) (eraseTerm b)

def eraseFormula : TypedFormula Γ → Formula
  | .truth => .truth
  | .falsity => .falsity
  | .eq a b => .eq (eraseTerm a) (eraseTerm b)
  | .conj p q => .conj (eraseFormula p) (eraseFormula q)
  | .imp p q => .imp (eraseFormula p) (eraseFormula q)
  | .all a p => .all a (eraseFormula p)
  | .ex a p => .ex a (eraseFormula p)

def lookupVar : (Γ : List Ty) → Nat → Option (Σ a, Var Γ a)
  | [], _ => none
  | a :: _, 0 => some ⟨a, .zero⟩
  | _ :: Γ, n + 1 => do
      let ⟨a, v⟩ ← lookupVar Γ n
      return ⟨a, .succ v⟩

def expect (a : Ty) (t : Σ b, TypedTerm Γ b) : Option (TypedTerm Γ a) :=
  if h : t.1 = a then some (h ▸ t.2) else none

def elaborate (Γ : List Ty) : Term → Option (Σ a, TypedTerm Γ a)
  | .bound n => do
      let ⟨a, v⟩ ← lookupVar Γ n
      return ⟨a, .bound v⟩
  | .free _ => none
  | .zero => some ⟨.scalar, .zero⟩
  | .one => some ⟨.scalar, .one⟩
  | .boolean b => some ⟨.boolean, .boolean b⟩
  | .neg t => do return ⟨.scalar, .neg (← expect .scalar (← elaborate Γ t))⟩
  | .inv t => do return ⟨.scalar, .inv (← expect .scalar (← elaborate Γ t))⟩
  | .star t => do return ⟨.scalar, .star (← expect .scalar (← elaborate Γ t))⟩
  | .add a b => do return ⟨.scalar, .add (← expect .scalar (← elaborate Γ a))
      (← expect .scalar (← elaborate Γ b))⟩
  | .mul a b => do return ⟨.scalar, .mul (← expect .scalar (← elaborate Γ a))
      (← expect .scalar (← elaborate Γ b))⟩
  | .pair a b => do
      let ⟨ta, a⟩ ← elaborate Γ a
      let ⟨tb, b⟩ ← elaborate Γ b
      return ⟨.prod ta tb, .pair a b⟩
  | .fst t => do
      let ⟨.prod a _, t⟩ ← elaborate Γ t | none
      return ⟨a, .fst t⟩
  | .snd t => do
      let ⟨.prod _ b, t⟩ ← elaborate Γ t | none
      return ⟨b, .snd t⟩
  | .lam a t => do
      let ⟨b, t⟩ ← elaborate (a :: Γ) t
      return ⟨.arrow a b, .lam t⟩
  | .app f t => do
      let ⟨.arrow a b, f⟩ ← elaborate Γ f | none
      return ⟨b, .app f (← expect a (← elaborate Γ t))⟩
  | .nil a => some ⟨.list a, .nil⟩
  | .cons a xs => do
      let ⟨aTy, a⟩ ← elaborate Γ a
      return ⟨.list aTy, .cons a (← expect (.list aTy) (← elaborate Γ xs))⟩
  | .map xs body => do
      let ⟨.list a, xs⟩ ← elaborate Γ xs | none
      let ⟨b, body⟩ ← elaborate (a :: Γ) body
      return ⟨.list b, .map xs body⟩
  | .sum xs body => do
      let ⟨.list a, xs⟩ ← elaborate Γ xs | none
      return ⟨.scalar, .sum xs (← expect .scalar (← elaborate (a :: Γ) body))⟩
  | .ite c a b => do
      let c ← expect .boolean (← elaborate Γ c)
      let ⟨aTy, a⟩ ← elaborate Γ a
      return ⟨aTy, .ite c a (← expect aTy (← elaborate Γ b))⟩

def elaborateFormula (Γ : List Ty) : Formula → Option (TypedFormula Γ)
  | .truth => some .truth
  | .falsity => some .falsity
  | .eq a b => do
      let ⟨aTy, a⟩ ← elaborate Γ a
      return .eq a (← expect aTy (← elaborate Γ b))
  | .conj p q => do return .conj (← elaborateFormula Γ p) (← elaborateFormula Γ q)
  | .imp p q => do return .imp (← elaborateFormula Γ p) (← elaborateFormula Γ q)
  | .all a p => do return .all a (← elaborateFormula (a :: Γ) p)
  | .ex a p => do return .ex a (← elaborateFormula (a :: Γ) p)

end Concise.NativeJointElaboration
