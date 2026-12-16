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

theorem liftRenaming_compatible (r : Renaming Γ Δ)
    (ρ : Env Scalar Index Γ) (σ : Env Scalar Index Δ)
    (h : ∀ {b} (v : Var Γ b), σ.get (r v) = ρ.get v)
    (x : Carrier Scalar Index a) :
    ∀ {b} (v : Var (a :: Γ) b), (Env.cons x σ).get (liftRenaming r v) =
      (Env.cons x ρ).get v := by
  intro b v
  cases v with
  | zero => rfl
  | succ v => exact h v

theorem congrArgTwo (f : α → β → γ) {a a' : α} {b b' : β}
    (ha : a = a') (hb : b = b') : f a b = f a' b' := by
  cases ha
  cases hb
  rfl

theorem renameTerm_sound (ops : ScalarOps Scalar) (t : TypedTerm Γ a)
    (r : Renaming Γ Δ) (ρ : Env Scalar Index Γ) (σ : Env Scalar Index Δ)
    (h : ∀ {b} (v : Var Γ b), σ.get (r v) = ρ.get v) :
    evalTerm ops (renameTerm r t) σ = evalTerm ops t ρ := by
  induction t generalizing Δ with
  | bound v => exact h v
  | zero => rfl
  | one => rfl
  | boolean b => rfl
  | neg t ih => exact congrArg ops.neg (ih r ρ σ h)
  | add a b ia ib => exact congrArgTwo ops.add (ia r ρ σ h) (ib r ρ σ h)
  | mul a b ia ib => exact congrArgTwo ops.mul (ia r ρ σ h) (ib r ρ σ h)
  | inv t ih => exact congrArg ops.inv (ih r ρ σ h)
  | star t ih => exact congrArg ops.star (ih r ρ σ h)
  | pair a b ia ib => exact congrArgTwo Prod.mk (ia r ρ σ h) (ib r ρ σ h)
  | fst t ih => exact congrArg Prod.fst (ih r ρ σ h)
  | snd t ih => exact congrArg Prod.snd (ih r ρ σ h)
  | lam t ih =>
    funext x
    exact ih (liftRenaming r) (.cons x ρ) (.cons x σ) (liftRenaming_compatible r ρ σ h x)
  | app f t ihf iht => exact congrArgTwo (fun f x => f x) (ihf r ρ σ h) (iht r ρ σ h)
  | nil => rfl
  | cons a xs ia ix => exact congrArgTwo List.cons (ia r ρ σ h) (ix r ρ σ h)
  | map xs body ix ib =>
    simp only [renameTerm, evalTerm]
    rw [ix r ρ σ h]
    have hb := funext (fun x => ib (liftRenaming r) (.cons x ρ) (.cons x σ)
      (liftRenaming_compatible r ρ σ h x))
    rw [hb]
  | sum xs body ix ib =>
    simp only [renameTerm, evalTerm]
    rw [ix r ρ σ h]
    have hb := funext (fun x => ib (liftRenaming r) (.cons x ρ) (.cons x σ)
      (liftRenaming_compatible r ρ σ h x))
    simp only [congrFun hb]
  | ite c a b ic ia ib =>
    simp only [renameTerm, evalTerm, ic r ρ σ h, ia r ρ σ h, ib r ρ σ h]

theorem renameFormula_sound (ops : ScalarOps Scalar) (f : TypedFormula Γ)
    (r : Renaming Γ Δ) (ρ : Env Scalar Index Γ) (σ : Env Scalar Index Δ)
    (h : ∀ {b} (v : Var Γ b), σ.get (r v) = ρ.get v) :
    evalFormula ops (renameFormula r f) σ ↔ evalFormula ops f ρ := by
  induction f generalizing Δ with
  | truth => exact Iff.rfl
  | falsity => exact Iff.rfl
  | eq a b =>
    simp only [renameFormula, evalFormula, renameTerm_sound ops a r ρ σ h,
      renameTerm_sound ops b r ρ σ h]
  | conj p q ip iq => exact and_congr (ip r ρ σ h) (iq r ρ σ h)
  | imp p q ip iq => exact imp_congr (ip r ρ σ h) (iq r ρ σ h)
  | all a p ih =>
    exact forall_congr' (fun x => ih (liftRenaming r) (.cons x ρ) (.cons x σ)
      (liftRenaming_compatible r ρ σ h x))
  | ex a p ih =>
    exact exists_congr (fun x => ih (liftRenaming r) (.cons x ρ) (.cons x σ)
      (liftRenaming_compatible r ρ σ h x))

theorem liftSubstitution_compatible (ops : ScalarOps Scalar) (s : Substitution Γ Δ)
    (ρ : Env Scalar Index Γ) (σ : Env Scalar Index Δ)
    (h : ∀ {b} (v : Var Γ b), evalTerm ops (s v) σ = ρ.get v)
    (x : Carrier Scalar Index a) :
    ∀ {b} (v : Var (a :: Γ) b), evalTerm ops (liftSubstitution s v) (.cons x σ) =
      (Env.cons x ρ).get v := by
  intro b v
  cases v with
  | zero => rfl
  | succ v =>
    exact (renameTerm_sound ops (s v) (fun w => .succ w) σ (.cons x σ)
      (fun _ => rfl)).trans (h v)

theorem substTerm_sound (ops : ScalarOps Scalar) (t : TypedTerm Γ a)
    (r : Substitution Γ Δ) (ρ : Env Scalar Index Γ) (σ : Env Scalar Index Δ)
    (h : ∀ {b} (v : Var Γ b), evalTerm ops (r v) σ = ρ.get v) :
    evalTerm ops (substTerm r t) σ = evalTerm ops t ρ := by
  induction t generalizing Δ with
  | bound v => exact h v
  | zero => rfl
  | one => rfl
  | boolean b => rfl
  | neg t ih => exact congrArg ops.neg (ih r ρ σ h)
  | add a b ia ib => exact congrArgTwo ops.add (ia r ρ σ h) (ib r ρ σ h)
  | mul a b ia ib => exact congrArgTwo ops.mul (ia r ρ σ h) (ib r ρ σ h)
  | inv t ih => exact congrArg ops.inv (ih r ρ σ h)
  | star t ih => exact congrArg ops.star (ih r ρ σ h)
  | pair a b ia ib => exact congrArgTwo Prod.mk (ia r ρ σ h) (ib r ρ σ h)
  | fst t ih => exact congrArg Prod.fst (ih r ρ σ h)
  | snd t ih => exact congrArg Prod.snd (ih r ρ σ h)
  | lam t ih =>
    funext x
    exact ih (liftSubstitution r) (.cons x ρ) (.cons x σ) (liftSubstitution_compatible ops r ρ σ h x)
  | app f t ihf iht => exact congrArgTwo (fun f x => f x) (ihf r ρ σ h) (iht r ρ σ h)
  | nil => rfl
  | cons a xs ia ix => exact congrArgTwo List.cons (ia r ρ σ h) (ix r ρ σ h)
  | map xs body ix ib =>
    simp only [substTerm, evalTerm]
    rw [ix r ρ σ h]
    have hb := funext (fun x => ib (liftSubstitution r) (.cons x ρ) (.cons x σ)
      (liftSubstitution_compatible ops r ρ σ h x))
    rw [hb]
  | sum xs body ix ib =>
    simp only [substTerm, evalTerm]
    rw [ix r ρ σ h]
    have hb := funext (fun x => ib (liftSubstitution r) (.cons x ρ) (.cons x σ)
      (liftSubstitution_compatible ops r ρ σ h x))
    simp only [congrFun hb]
  | ite c a b ic ia ib =>
    simp only [substTerm, evalTerm, ic r ρ σ h, ia r ρ σ h, ib r ρ σ h]

theorem substFormula_sound (ops : ScalarOps Scalar) (f : TypedFormula Γ)
    (r : Substitution Γ Δ) (ρ : Env Scalar Index Γ) (σ : Env Scalar Index Δ)
    (h : ∀ {b} (v : Var Γ b), evalTerm ops (r v) σ = ρ.get v) :
    evalFormula ops (substFormula r f) σ ↔ evalFormula ops f ρ := by
  induction f generalizing Δ with
  | truth => exact Iff.rfl
  | falsity => exact Iff.rfl
  | eq a b =>
    simp only [substFormula, evalFormula, substTerm_sound ops a r ρ σ h,
      substTerm_sound ops b r ρ σ h]
  | conj p q ip iq => exact and_congr (ip r ρ σ h) (iq r ρ σ h)
  | imp p q ip iq => exact imp_congr (ip r ρ σ h) (iq r ρ σ h)
  | all a p ih =>
    exact forall_congr' (fun x => ih (liftSubstitution r) (.cons x ρ) (.cons x σ)
      (liftSubstitution_compatible ops r ρ σ h x))
  | ex a p ih =>
    exact exists_congr (fun x => ih (liftSubstitution r) (.cons x ρ) (.cons x σ)
      (liftSubstitution_compatible ops r ρ σ h x))

theorem singleTerm_sound (ops : ScalarOps Scalar) (body : TypedTerm (a :: Γ) b)
    (t : TypedTerm Γ a) (ρ : Env Scalar Index Γ) :
    evalTerm ops (substTerm (single t) body) ρ =
      evalTerm ops body (.cons (evalTerm ops t ρ) ρ) := by
  apply substTerm_sound
  intro b v
  cases v <;> rfl

theorem singleFormula_sound (ops : ScalarOps Scalar) (body : TypedFormula (a :: Γ))
    (t : TypedTerm Γ a) (ρ : Env Scalar Index Γ) :
    evalFormula ops (substFormula (single t) body) ρ ↔
      evalFormula ops body (.cons (evalTerm ops t ρ) ρ) := by
  apply substFormula_sound
  intro b v
  cases v <;> rfl

end Concise.NativeJointSubstitution
