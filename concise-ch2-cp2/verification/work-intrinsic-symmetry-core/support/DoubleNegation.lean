namespace Concise.Front

/-- A specialization of the earlier logical supplement's construction.
    Add one identity to a type in which every point is double-negation
    equal to a chosen zero. -/
def collapseMul {A : Type} (z : A) : Option A → Option A → Option A
  | none,b => b
  | a,none => a
  | some _,some _ => some z

def collapseInv {A : Type} (z : A) : Option A → Option A
  | none => none
  | some _ => some z

@[reducible]
def collapseGroup {A : Type} (z : A) (dense : ∀ x, ¬¬ x=z) :
    GroupWithZero (Option A) where
  mul := collapseMul z
  one := none
  zero := some z
  inv := collapseInv z
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  one_mul := by intro a; cases a <;> rfl
  mul_one := by intro a; cases a <;> rfl
  zero_mul := by intro a; cases a <;> rfl
  mul_zero := by intro a; cases a <;> rfl
  inv_zero := rfl
  exists_pair_ne := ⟨none,some z,by intro h; cases h⟩
  mul_inv_cancel := by
    intro a ne
    cases a with
    | none => rfl
    | some x => exact (dense x fun e => ne (congrArg some e)).elim

theorem divisionEquality (rule : divisionRule.{0}) {A : Type} {x y : A}
    (nn : ¬¬ x=y) : x=y := by
  let B := {a : A // ¬¬ a=y}
  let z : B := ⟨y,fun n => n rfl⟩
  let a : B := ⟨x,nn⟩
  have dense (t : B) : ¬¬ t=z := by
    intro no
    obtain ⟨v,h⟩ := t
    apply h
    intro e
    subst v
    exact no rfl
  have h : (none : Option B) = some z ∨ some a = some z :=
    Eq.mp (@rule (Option B) (collapseGroup z dense) none (some a)) rfl
  cases h with
  | inl e => cases e
  | inr e => exact congrArg Subtype.val (Option.some.inj e)

/-- Equal classes cannot have refutably different representatives.
    The test uses only the twice iterated Boolean function comparison. -/
theorem quotientReject (num : numeralRule.{0}) (ext : typeExt)
    (weak : ∀ P : Prop, ¬P ∨ ¬¬P) {A : Type} [s : Setoid A] {a b : A}
    (e : Quot.mk s.r a = Quot.mk s.r b) : ¬¬ a ≈ b := by
  let P (x : A) := against (against (¬¬ a ≈ x))
  have respect : ∀ x y : A, x ≈ y → P x = P y := by
    intro x y t
    cases weak (a ≈ x) with
    | inl no =>
      have l : ¬¬¬ a ≈ x := fun h => h no
      have r : ¬¬¬ a ≈ y := fun h => h (fun k => no (Setoid.trans k (Setoid.symm t)))
      exact (againstFalse num (againstYes ext l)).trans (againstFalse num (againstYes ext r)).symm
    | inr yes =>
      have r : ¬¬ a ≈ y := fun h => yes (fun k => h (Setoid.trans k t))
      exact congrArg against ((againstFalse num yes).trans (againstFalse num r).symm)
  have self : P a := againstYes ext (fun n => againstNo n (fun w => w (Setoid.refl _)))
  have same : P a = P b := congrArg (Quot.lift P respect) e
  exact fun no => againstNo (Eq.mp same self) (againstYes ext fun h => h no)

def quotientRules : Prop :=
  numeralRule.{0} ∧ divisionRule.{0} ∧ binaryCompatibility.{1,1,1}

theorem quotientDouble (h : quotientRules) {A : Type} [s : Setoid A] {a b : A} :
    Quot.mk s.r a = Quot.mk s.r b ↔ ¬¬ a ≈ b := by
  have ext : dependentExt.{0} := sectionsFromBinary h.2.2
  have rule : typeExt := fun {_ _ _ _} t => ext t
  refine ⟨quotientReject h.1 rule (division_weak h.2.1 ext),?_⟩
  intro nn
  exact divisionEquality h.2.1 (fun no => nn (fun p => no (@binaryBoundary.mp h.2.2 A s a b p)))

theorem effectiveIffStable (h : quotientRules) {A : Type} (s : Setoid A) :
    (∀ a b, Quot.mk s.r a = Quot.mk s.r b → s.r a b) ↔
    (∀ a b, (¬¬ s.r a b) → s.r a b) :=
  ⟨fun q a b p => q a b ((@quotientDouble h A s a b).mpr p),
   fun q a b p => q a b ((@quotientDouble h A s a b).mp p)⟩

end Concise.Front
