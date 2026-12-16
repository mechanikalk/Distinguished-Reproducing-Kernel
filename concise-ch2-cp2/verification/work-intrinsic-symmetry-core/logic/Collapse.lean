namespace Concise.Extraction
open LogicalStrength Tagged HelperLogic
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Joint Screen
universe u v w
variable {X : Type} {K : X → X → X → Prop} {e f o : X}


/-- Test just the deletion of one coordinate. -/
def erase : Prop := ∀ {α : Sort u} (p : α → Prop) (a : α),
  (∀ i, p i) = (p a ∧ ∀ i, i≠a → p i)

theorem splitSort (d : splitEq.{u}) {α : Sort u} (x y : α) : x=y ∨ x≠y := by
  rcases d (PLift.up x) (PLift.up y) with eq|ne
  · exact .inl (congrArg PLift.down eq)
  exact .inr (fun e => ne (congrArg PLift.up e))

theorem lower (fn : raw23.{u+1,1}) : pointwise.{u,1} := by
  have ext : pointwise.{u+1,1} := logic23obstruction.mp (function_logical fn)
  intro α β f g h
  have e : (fun i : PLift α => f i.down) = (fun i : PLift α => g i.down) :=
    ext (fun i => h i.down)
  exact congrArg (fun t : (i : PLift α) → β i.down => fun a => t ⟨a⟩) e

theorem quantified (ext : pointwise.{u,1}) {α : Sort u} {P Q : α → Prop}
    (eq : ∀ i, P i = Q i) : (∀ i, P i) = (∀ i, Q i) :=
  congrArg (fun F : α → Prop => ∀ i, F i) (ext eq)

theorem deletion (cut : raw27.{u}) (arr : raw15.{0}) (ext : pointwise.{u,1})
    (d : ∀ {α : Sort u} (x y : α), x=y ∨ x≠y) : erase.{u} := by
  intro α p a
  refine Eq.trans ?_ (@cut α p (fun i => i≠a) a)
  exact quantified ext (fun i => (@arr (p i) (i=a ∨ i≠a) ⟨d i a⟩).symm)

/-- Classical case analysis is available for a goal of equality of
    propositions even when the proposition being split is arbitrary. -/
theorem branch (d : splitEq.{0}) (A : Prop) {P Q : Prop}
    (pos : A → P=Q) (neg : (¬A) → P=Q) : P=Q :=
  (d P Q).resolve_right (fun ne => ne (neg (fun a => ne (pos a))))

theorem terminal_eq (neg : negativeEquality.{0}) (fn : raw23.{0,1})
    {α : Sort u} (i : α) (P : Prop) : (i≠i → P) = (¬False) :=
  (congrArg (fun t => t → P) (neg_false neg fn (i=i) rfl)).trans (empty_arrow fn P)

def chunks : (n : Nat) → (Fin n → Prop) → Prop :=
  Nat.rec (motive := fun n => (Fin n → Prop) → Prop)
    (fun _ => ¬False) (fun _ old p => p 0 ∧ old (fun i => p i.succ))

/-- To evaluate a finite family in any ordinary type, enumerate its
    active indices without repetition. The others must have value ¬False. -/
theorem evaluate (del : erase.{1}) (arr : raw15.{0}) (ext : pointwise.{1,1})
    (d : splitEq.{0}) (neg : negativeEquality.{0}) (fn : raw23.{0,1}) (vac : vacuous.{0})
    {α : Type} (n : Nat) (p : α → Prop) (j : Fin n → α)
    (inj : ∀ i k, j i=j k → i=k)
    (inactive : ∀ a, (∀ i, a ≠ j i) → p a=(¬False)) :
    (∀ a, p a) = chunks n (fun i => p (j i)) := by
  induction n generalizing p with
  | zero =>
    have e : (∀ a, p a) = (∀ _ : α, ¬False) :=
      quantified ext (fun a => inactive a (fun i => (Nat.not_lt_zero _ i.isLt).elim))
    exact e.trans (vac α)
  | succ n ih =>
    let r : α → Prop := fun a => a≠j 0 → p a
    let y : Fin n → α := fun i => j i.succ
    have ni (i : Fin n) : y i ≠ j 0 := by
      intro h
      have e := congrArg Fin.val (inj i.succ 0 h)
      exact Nat.noConfusion e
    have inject (i k : Fin n) (h : y i=y k) : i=k :=
      Fin.ext (Nat.succ.inj (congrArg Fin.val (inj i.succ k.succ h)))
    have stop (a : α) (miss : ∀ i, a ≠ y i) : r a=(¬False) := by
      rcases d a (j 0) with eq|ne
      · subst a
        exact terminal_eq neg fn _ _
      apply Eq.trans (@arr (p a) (a≠j 0) ⟨ne⟩)
      apply inactive
      rintro ⟨i,hi⟩
      cases i with
      | zero => exact ne
      | succ i => exact miss ⟨i,Nat.lt_of_succ_lt_succ hi⟩
    have tail := ih r y inject stop
    have clean : (fun i => r (y i)) = (fun i => p (y i)) :=
      ext (fun i => @arr (p (y i)) (y i≠j 0) ⟨ni i⟩)
    exact (del p (j 0)).trans (congrArg (And (p (j 0)))
      (tail.trans (congrArg (chunks n) clean)))

theorem finite (del : erase.{1}) (arr : raw15.{0}) (ext : pointwise.{1,1})
    (d : splitEq.{0}) (neg : negativeEquality.{0}) (fn : raw23.{0,1})
    (vac : vacuous.{0}) : raw24 := by
  have ev (n : Nat) (p : Fin n → Prop) : (∀ i, p i) = chunks n p :=
    evaluate del arr ext d neg fn vac n p (fun i => i) (fun _ _ e => e)
      (fun a miss => (miss a rfl).elim)
  intro n p
  exact (ev _ p).trans (congrArg (And (p 0)) (ev n (fun i => p i.succ)).symm)

end Concise.Extraction
