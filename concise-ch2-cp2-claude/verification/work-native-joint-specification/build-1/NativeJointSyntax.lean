import Init

/-! Generic typed function/product/list syntax. `wellFormed` is a syntax/type
check only: it is deliberately not a proof checker or a truth predicate. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
namespace Concise.NativeJointSyntax

inductive Ty where
  | scalar | boolean | index
  | prod : Ty → Ty → Ty
  | arrow : Ty → Ty → Ty
  | list : Ty → Ty
  deriving BEq

inductive Term where
  | bound : Nat → Term
  | free : Nat → Term
  | zero | one
  | boolean : Bool → Term
  | neg : Term → Term
  | add : Term → Term → Term
  | mul : Term → Term → Term
  | inv : Term → Term
  | star : Term → Term
  | pair : Term → Term → Term
  | fst : Term → Term
  | snd : Term → Term
  | lam : Ty → Term → Term
  | app : Term → Term → Term
  | nil : Ty → Term
  | cons : Term → Term → Term
  | map : Term → Term → Term
  | sum : Term → Term → Term
  | ite : Term → Term → Term → Term

inductive Formula where
  | truth | falsity
  | eq : Term → Term → Formula
  | conj : Formula → Formula → Formula
  | imp : Formula → Formula → Formula
  | all : Ty → Formula → Formula
  | ex : Ty → Formula → Formula

def lookup : List Ty → Nat → Option Ty
  | [], _ => none
  | t :: _, 0 => some t
  | _ :: ts, n + 1 => lookup ts n

def infer (Γ : List Ty) : Term → Option Ty
  | .bound n => lookup Γ n
  | .free _ => none
  | .zero | .one => some .scalar
  | .boolean _ => some .boolean
  | .neg t | .inv t | .star t =>
      if infer Γ t == some .scalar then some .scalar else none
  | .add a b | .mul a b =>
      if infer Γ a == some .scalar && infer Γ b == some .scalar
      then some .scalar else none
  | .pair a b => do return .prod (← infer Γ a) (← infer Γ b)
  | .fst t => match infer Γ t with | some (.prod a _) => some a | _ => none
  | .snd t => match infer Γ t with | some (.prod _ b) => some b | _ => none
  | .lam a t => do return .arrow a (← infer (a :: Γ) t)
  | .app f t => match infer Γ f, infer Γ t with
      | some (.arrow a b), some a' => if a == a' then some b else none
      | _, _ => none
  | .nil a => some (.list a)
  | .cons a xs => match infer Γ a, infer Γ xs with
      | some t, some (.list t') => if t == t' then some (.list t) else none
      | _, _ => none
  | .map xs body => match infer Γ xs with
      | some (.list a) => do return .list (← infer (a :: Γ) body)
      | _ => none
  | .sum xs body => match infer Γ xs with
      | some (.list a) =>
          if infer (a :: Γ) body == some .scalar then some .scalar else none
      | _ => none
  | .ite c a b =>
      if infer Γ c == some .boolean then
        match infer Γ a, infer Γ b with
        | some t, some t' => if t == t' then some t else none
        | _, _ => none
      else none

def wellFormed (Γ : List Ty) : Formula → Bool
  | .truth | .falsity => true
  | .eq a b => match infer Γ a, infer Γ b with
      | some t, some t' => t == t'
      | _, _ => false
  | .conj p q | .imp p q => wellFormed Γ p && wellFormed Γ q
  | .all t p | .ex t p => wellFormed (t :: Γ) p

/-- Insert one binder, capturing only the chosen free construction variable.
Existing escaping bound indices are lifted; nested local indices stay fixed. -/
def abstractTerm (name depth : Nat) : Term → Term
  | .free n => if n == name then .bound depth else .free n
  | .bound n => if depth ≤ n then .bound (n + 1) else .bound n
  | .zero => .zero
  | .one => .one
  | .boolean b => .boolean b
  | .neg t => .neg (abstractTerm name depth t)
  | .inv t => .inv (abstractTerm name depth t)
  | .star t => .star (abstractTerm name depth t)
  | .add a b => .add (abstractTerm name depth a) (abstractTerm name depth b)
  | .mul a b => .mul (abstractTerm name depth a) (abstractTerm name depth b)
  | .pair a b => .pair (abstractTerm name depth a) (abstractTerm name depth b)
  | .fst t => .fst (abstractTerm name depth t)
  | .snd t => .snd (abstractTerm name depth t)
  | .lam t body => .lam t (abstractTerm name (depth + 1) body)
  | .app a b => .app (abstractTerm name depth a) (abstractTerm name depth b)
  | .nil t => .nil t
  | .cons a b => .cons (abstractTerm name depth a) (abstractTerm name depth b)
  | .map xs body => .map (abstractTerm name depth xs) (abstractTerm name (depth + 1) body)
  | .sum xs body => .sum (abstractTerm name depth xs) (abstractTerm name (depth + 1) body)
  | .ite c a b => .ite (abstractTerm name depth c)
      (abstractTerm name depth a) (abstractTerm name depth b)

def abstractFormula (name depth : Nat) : Formula → Formula
  | .truth => .truth
  | .falsity => .falsity
  | .eq a b => .eq (abstractTerm name depth a) (abstractTerm name depth b)
  | .conj p q => .conj (abstractFormula name depth p) (abstractFormula name depth q)
  | .imp p q => .imp (abstractFormula name depth p) (abstractFormula name depth q)
  | .all t p => .all t (abstractFormula name (depth + 1) p)
  | .ex t p => .ex t (abstractFormula name (depth + 1) p)

def lambda (name : Nat) (ty : Ty) (body : Term) : Term :=
  .lam ty (abstractTerm name 0 body)
def all (name : Nat) (ty : Ty) (body : Formula) : Formula :=
  .all ty (abstractFormula name 0 body)
def exists (name : Nat) (ty : Ty) (body : Formula) : Formula :=
  .ex ty (abstractFormula name 0 body)
def sum (name : Nat) (rows body : Term) : Term :=
  .sum rows (abstractTerm name 0 body)

theorem escaped_index_rejected : wellFormed [] (.eq (.bound 0) .zero) = false := by decide
theorem escaped_free_rejected : wellFormed [] (.eq (.free 0) .zero) = false := by decide
theorem scalar_application_rejected :
    wellFormed [] (.eq (.app .one .zero) .zero) = false := by decide
theorem sum_requires_list : wellFormed [] (.eq (.sum .zero .one) .one) = false := by decide
theorem lambda_application_well_typed :
    wellFormed [] (.eq (.app (.lam .scalar (.bound 0)) .one) .one) = true := by decide

end Concise.NativeJointSyntax
