
/-- Six literal helpers and the classical logical consequence of the archive. -/
def six : Prop :=
  t001.{0} ∧ t034 ∧ t036.{1} ∧ t045.{0} ∧ t047.{1,1} ∧ t048.{0} ∧ eliminate

theorem sixOf (h : filtered ∧ Recovery.derivation ∧ Recovery.complete ∧ residual) : six := by
  obtain ⟨z,_,_,_,p,k,_,_,_,_,_,j,_,u,v,_,_,_,_,_,_,d⟩ := logical.mpr h
  exact ⟨z,p,k,j,u,v,d⟩

/-- The map itself needs no classical principle. -/
def codeTruth (P : Prop) := ∀ _ : PLift (¬P), False

theorem points (h : six) {A : Type} {f g : A → Prop}
    (eq : ∀ x, f x = g x) : (∀ x, f x) = (∀ x, g x) :=
  congrArg (fun k : A → Prop => ∀ x, k x) (ruleExt h.2.2.2.2.1 eq)

theorem zeroTest (h : six) : (false=true) = False :=
  falsePair h.1 (fun e => Bool.noConfusion e)

theorem allEmpty (h : six) (A : Type) :
    (∀ _ : A, ¬False) = (true=true) := by
  have nil : t045.{0} := h.2.2.2.1
  have all : t048.{0} := h.2.2.2.2.2.1
  refine Eq.trans ?_ (@all A (fun _ => false) []).symm
  exact points h (fun a => congrArg₂ (fun P Q : Prop => P → Q) (@nil A a).symm (zeroTest h).symm)

theorem topTest (h : six) : (¬False) = (true=true) :=
  (@h.2.2.1 (¬False) Unit ⟨()⟩).symm.trans (allEmpty h Unit)

theorem codePos (h : six) {P : Prop} (p : P) : codeTruth P = (true=true) :=
  (points h (A:=PLift (¬P)) (f:=fun _ => False) (g:=fun _ => ¬False)
    (fun a => (a.down p).elim)).trans (allEmpty h _)

theorem codeNeg (h : six) {P : Prop} (p : ¬P) : codeTruth P = False :=
  @h.2.2.1 False (PLift (¬P)) ⟨⟨p⟩⟩

theorem codeRead (h : six) (P : Prop) : codeTruth P ↔ P :=
  ⟨fun n => h.2.2.2.2.2.2 P (fun f => n ⟨f⟩),fun p n => n.down p⟩

theorem extCode (h : six) {P Q : Prop} :
    codeTruth P = codeTruth Q ↔ (P ↔ Q) := by
  constructor
  · intro e
    exact (codeRead h _).symm.trans ((Iff.of_eq e).trans (codeRead h _))
  intro e
  cases splitTruth h.2.2.2.2.2.2 P with
  | inl p => exact (codePos h p).trans (codePos h (e.mp p)).symm
  | inr p => exact (codeNeg h p).trans (codeNeg h (e.not.mp p)).symm

theorem codeBool (h : six) (P : Prop) : ∃ b : Bool, codeTruth P = (b=true) := by
  cases splitTruth h.2.2.2.2.2.2 P with
  | inl p => exact ⟨true,codePos h p⟩
  | inr p => exact ⟨false,(codeNeg h p).trans (zeroTest h).symm⟩

theorem canonBool (h : six) (b : Bool) : codeTruth (b=true) = (b=true) := by
  cases b
  · exact (codeNeg h (fun e : false=true => Bool.noConfusion e)).trans (zeroTest h).symm
  exact codePos h rfl

theorem classifyTruth (h : six) (P : Prop) :
    codeTruth P = P ↔ ∃ b : Bool, P = (b=true) := by
  refine ⟨fun e => e ▸ codeBool h P,?_⟩
  rintro ⟨b,rfl⟩
  exact canonBool h b

theorem fixedAnd (h : six) (P Q : Prop) :
    codeTruth (P ∧ Q) = (codeTruth P ∧ codeTruth Q) := by
  obtain ⟨a,u⟩ := codeBool h P
  obtain ⟨b,v⟩ := codeBool h Q
  have k := (boolAnd h.2.1 a b).trans (congrArg₂ And u.symm v.symm)
  exact ((extCode h).mpr ((and_congr (codeRead h P).symm (codeRead h Q).symm).trans
    (Iff.of_eq k.symm))).trans ((canonBool h _).trans k)

theorem fixedOr (h : six) (P Q : Prop) :
    codeTruth (P ∨ Q) = (codeTruth P ∨ codeTruth Q) := by
  obtain ⟨a,u⟩ := codeBool h P
  obtain ⟨b,v⟩ := codeBool h Q
  let x : Expr := .select (fun _ => a)
  let y : Expr := .select (fun _ => b)
  let ρ : Nat → Nat := fun _ => 0
  have w : ((a || b) = true) = (a = true ∨ b = true) :=
    (h.2.1 (.join x y) 0 true ρ).symm.trans
      (congrArg₂ Or (h.2.1 x 0 true ρ) (h.2.1 y 0 true ρ))
  have k := w.trans (congrArg₂ Or u.symm v.symm)
  exact ((extCode h).mpr ((or_congr (codeRead h P).symm (codeRead h Q).symm).trans
    (Iff.of_eq k.symm))).trans ((canonBool h _).trans k)

theorem fixedNot (h : six) (P : Prop) : codeTruth (¬P) = (¬codeTruth P) := by
  cases splitTruth h.2.2.2.2.2.2 P with
  | inl p =>
    let a : Expr := .select (fun _ => true)
    let ρ : Nat → Nat := fun _ => 0
    have z : (true=false) = False := falsePair h.1 (fun e => Bool.noConfusion e)
    have b : (¬(true=true)) = False :=
      (congrArg Not (h.2.1 a 0 true ρ).symm).trans ((h.2.1 a 0 false ρ).trans z)
    exact (codeNeg h (fun n => n p)).trans ((congrArg Not (codePos h p)).trans b).symm
  | inr n => exact (codePos h n).trans ((congrArg Not (codeNeg h n)).trans (topTest h)).symm

/-- Every small universal statement is represented by an equality of
    two sections. This normalizes a failed universal without choice. -/
theorem allAsEquality (h : six) {A : Type} (P : A → Prop) :
    (∀ a, codeTruth (P a)) =
      ((fun (a : A) (_ : PLift (¬P a)) => false) =
       (fun (a : A) (_ : PLift (¬P a)) => true)) := by
  let f := fun (a : A) (_ : PLift (¬P a)) => false
  let g := fun (a : A) (_ : PLift (¬P a)) => true
  have u : t047.{1,1} := h.2.2.2.2.1
  refine Eq.trans ?_ (@u A _ f g).symm
  apply points h
  intro a
  refine Eq.trans ?_ (@u _ _ (f a) (g a)).symm
  exact congrArg (fun X : Prop => ∀ _ : PLift (¬P a), X) (zeroTest h).symm

theorem fixedAll (h : six) {A : Type} (P : A → Prop) :
    codeTruth (∀ a, P a) = (∀ a, codeTruth (P a)) := by
  cases splitTruth h.2.2.2.2.2.2 (∀ a, P a) with
  | inl u =>
    refine (codePos h u).trans ((allEmpty h A).symm.trans ?_)
    exact points h (fun a => (topTest h).trans (codePos h (u a)).symm)
  | inr n =>
    refine (codeNeg h n).trans (Eq.symm ((allAsEquality h P).trans (falsePair h.1 ?_)))
    intro eq
    have all := Eq.mpr (allAsEquality h P) eq
    exact n (fun a => (codeRead h _).mp (all a))

theorem fixedTruth (h : six) : identify ↔ ∀ P, codeTruth P = P := by
  constructor
  · exact fun e P => e (codeRead h P)
  intro u P Q same
  exact (u P).symm.trans (((extCode h).mpr same).trans (u Q))

/-- The kernel equality on the quotient reflects equivalence
    without assuming soundness in the opposite direction. -/
theorem classToCode (h : six) {P Q : Prop}
    (e : Quot.mk Iff P = Quot.mk Iff Q) : codeTruth P = codeTruth Q :=
  congrArg (Quot.lift (r:=Iff) codeTruth (fun _ _ k => (extCode h).mpr k)) e

theorem fixedClass (h : six) :
    (∀ P Q : Prop, (P ↔ Q) → Quot.mk Iff P = Quot.mk Iff Q) ↔
      ∀ P, Quot.mk Iff (codeTruth P) = Quot.mk Iff P := by
  constructor
  · exact fun e P => e _ _ (codeRead h P)
  intro u P Q same
  exact (u P).symm.trans ((congrArg (Quot.mk Iff) ((extCode h).mpr same)).trans (u Q))

open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

/-- Before any Boolean normalization, recording at each depth is equivalent
    to the original proposition. Reading a positive record returns a proof. -/
theorem loop {X : Type} {K : X → X → X → Prop} (w : WholeComparison K)
    (n : Nat) (P : Prop) : fold_record K n P ↔ P := by
  obtain ⟨e,f,o,test,prod⟩ := w.trial
  have r := w.returns test prod
  induction n with
  | zero => exact Iff.rfl
  | succ n ih => exact (Range.early_iff r _).trans ((r.source.verified _).trans ih)

/-- On the coded propositions the entire finite-depth law holds by literal
    equality. This is independent of which whole comparison is used. -/
theorem codeLoop (h : six) {X : Type} {K : X → X → X → Prop} (w : WholeComparison K)
    (n : Nat) (P : Prop) : codeTruth (fold_record K n P) = codeTruth P :=
  (extCode h).mpr (loop w n P)

theorem allCodes (h : six) {X : Type} {K : X → X → X → Prop} (w : WholeComparison K)
    (n : Nat) : (fun P => codeTruth (fold_record K n P)) = codeTruth :=
  ruleExt h.2.2.2.2.1 (fun P => codeLoop h w n P)
