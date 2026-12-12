import NativeJointTypedMeaning

/-! Capture-avoiding typed renaming and substitution for the full joint
language. These are generic binder operations, not target-specific proof rules. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
namespace Concise.NativeJointSubstitution
open NativeJointSyntax NativeJointElaboration NativeJointTypedMeaning

abbrev Renaming (Γ Δ : List Ty) := ∀ {a}, Var Γ a → Var Δ a

def liftRenaming (r : Renaming Γ Δ) : Renaming (a :: Γ) (a :: Δ)
  | _, .zero => .zero
  | _, .succ v => .succ (r v)

def renameTerm (r : Renaming Γ Δ) : TypedTerm Γ a → TypedTerm Δ a
  | .bound v => .bound (r v)
  | .zero => .zero
  | .one => .one
  | .boolean b => .boolean b
  | .neg t => .neg (renameTerm r t)
  | .add a b => .add (renameTerm r a) (renameTerm r b)
  | .mul a b => .mul (renameTerm r a) (renameTerm r b)
  | .inv t => .inv (renameTerm r t)
  | .star t => .star (renameTerm r t)
  | .pair a b => .pair (renameTerm r a) (renameTerm r b)
  | .fst t => .fst (renameTerm r t)
  | .snd t => .snd (renameTerm r t)
  | .lam t => .lam (renameTerm (liftRenaming r) t)
  | .app f t => .app (renameTerm r f) (renameTerm r t)
  | .nil => .nil
  | .cons a xs => .cons (renameTerm r a) (renameTerm r xs)
  | .map xs body => .map (renameTerm r xs) (renameTerm (liftRenaming r) body)
  | .sum xs body => .sum (renameTerm r xs) (renameTerm (liftRenaming r) body)
  | .ite c a b => .ite (renameTerm r c) (renameTerm r a) (renameTerm r b)

def renameFormula (r : Renaming Γ Δ) : TypedFormula Γ → TypedFormula Δ
  | .truth => .truth
  | .falsity => .falsity
  | .eq a b => .eq (renameTerm r a) (renameTerm r b)
  | .conj p q => .conj (renameFormula r p) (renameFormula r q)
  | .imp p q => .imp (renameFormula r p) (renameFormula r q)
  | .all a p => .all a (renameFormula (liftRenaming r) p)
  | .ex a p => .ex a (renameFormula (liftRenaming r) p)

abbrev Substitution (Γ Δ : List Ty) := ∀ {a}, Var Γ a → TypedTerm Δ a

def liftSubstitution (s : Substitution Γ Δ) : Substitution (a :: Γ) (a :: Δ)
  | _, .zero => .bound .zero
  | _, .succ v => renameTerm (fun w => .succ w) (s v)

def substTerm (s : Substitution Γ Δ) : TypedTerm Γ a → TypedTerm Δ a
  | .bound v => s v
  | .zero => .zero
  | .one => .one
  | .boolean b => .boolean b
  | .neg t => .neg (substTerm s t)
  | .add a b => .add (substTerm s a) (substTerm s b)
  | .mul a b => .mul (substTerm s a) (substTerm s b)
  | .inv t => .inv (substTerm s t)
  | .star t => .star (substTerm s t)
  | .pair a b => .pair (substTerm s a) (substTerm s b)
  | .fst t => .fst (substTerm s t)
  | .snd t => .snd (substTerm s t)
  | .lam t => .lam (substTerm (liftSubstitution s) t)
  | .app f t => .app (substTerm s f) (substTerm s t)
  | .nil => .nil
  | .cons a xs => .cons (substTerm s a) (substTerm s xs)
  | .map xs body => .map (substTerm s xs) (substTerm (liftSubstitution s) body)
  | .sum xs body => .sum (substTerm s xs) (substTerm (liftSubstitution s) body)
  | .ite c a b => .ite (substTerm s c) (substTerm s a) (substTerm s b)

def substFormula (s : Substitution Γ Δ) : TypedFormula Γ → TypedFormula Δ
  | .truth => .truth
  | .falsity => .falsity
  | .eq a b => .eq (substTerm s a) (substTerm s b)
  | .conj p q => .conj (substFormula s p) (substFormula s q)
  | .imp p q => .imp (substFormula s p) (substFormula s q)
  | .all a p => .all a (substFormula (liftSubstitution s) p)
  | .ex a p => .ex a (substFormula (liftSubstitution s) p)

def single (t : TypedTerm Γ a) : Substitution (a :: Γ) Γ
  | _, .zero => t
  | _, .succ v => .bound v

end Concise.NativeJointSubstitution
