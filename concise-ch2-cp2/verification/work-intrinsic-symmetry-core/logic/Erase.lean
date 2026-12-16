namespace Concise.Extraction
open LogicalStrength Tagged HelperLogic
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Joint Screen
universe u v w
variable {X : Type} {K : X → X → X → Prop} {e f o : X}


theorem right (small : raw15.{1}) (del : erase.{1}) (neg : negativeEquality.{0})
    (fn : raw23.{0,1}) (P : Prop) : (P ∧ ¬False) = P := by
  have r : (∀ i : Unit, i≠() → P) = (¬False) :=
    (@small (()≠() → P) Unit ⟨()⟩).trans (terminal_eq neg fn () P)
  exact ((del (fun _ => P) ()).trans (congrArg (And P) r)).symm.trans
    (@small P Unit ⟨()⟩)

theorem lastIndex (del : erase.{1}) (arr : raw15.{0}) (fn : raw23.{1,1})
    (neg : negativeEquality.{0}) (ar : raw23.{0,1}) (n : Nat) (i : Fin n) (P : Fin n → Prop) :
    (∀ j, P j) = (P i ∧ ∀ j, (j.val ≠ i.val) → P j) := by
  have ext : pointwise.{1,1} := logic23obstruction.mp (function_logical fn)
  refine (del P i).trans (congrArg (And (P i)) (quantified ext ?_))
  intro j
  cases Nat.decEq j.val i.val with
  | isTrue e =>
    have h : j=i := Fin.ext e
    subst j
    exact (terminal_eq neg ar i (P i)).trans (terminal_eq neg ar i.val (P i)).symm
  | isFalse ne =>
    exact (@arr (P j) (j≠i) ⟨fun e => ne (congrArg Fin.val e)⟩).trans
      (@arr (P j) (j.val≠i.val) ⟨ne⟩).symm

theorem swap (del : erase.{1}) (arrow : raw15.{0}) (small : raw15.{1})
    (finite : raw24) (fn : raw23.{1,1}) (emptyFn : raw23.{0,1})
    (neg : negativeEquality.{0}) (unit : ∀ P : Prop, (P ∧ ¬False) = P) (A B : Prop) :
    (A ∧ B) = (B ∧ A) := by
  let P : Fin 2 → Prop := fun i => Nat.rec A (fun _ _ => B) i.val
  have left := (@finite 1 P).trans (congrArg (And A) (@small B (Fin 1) ⟨0⟩))
  have right := (@finite 1 (fun j : Fin 2 => j.val ≠ 1 → P j)).trans (congrArg₂ And
    (@arrow A (0≠(1:Nat)) ⟨fun e => Nat.noConfusion e⟩)
    ((final_value fn small (fun j => j.succ.val ≠ 1 → B)).trans (terminal neg emptyFn 1 B)))
  exact left.symm.trans ((lastIndex del arrow fn neg emptyFn 2 1 P).trans (congrArg (And B) (right.trans (unit A))))

theorem assoc (del : erase.{1}) (arrow : raw15.{0}) (small : raw15.{1})
    (finite : raw24) (fn : raw23.{1,1}) (emptyFn : raw23.{0,1})
    (neg : negativeEquality.{0}) (unit : ∀ P : Prop, (P ∧ ¬False) = P) : raw28 := by
  intro A B C
  let P : Fin 3 → Prop := fun i => Nat.rec A (fun n _ => Nat.rec B (fun _ _ => C) n) i.val
  have left := (@finite 2 P).trans (congrArg (And A) ((@finite 1 (fun j => P j.succ)).trans
    (congrArg (And B) (@small C (Fin 1) ⟨0⟩))))
  have right := (@finite 2 (fun j : Fin 3 => j.val ≠ 2 → P j)).trans (congrArg₂ And
    (@arrow A (0≠(2:Nat)) ⟨fun e => Nat.noConfusion e⟩)
    ((@finite 1 (fun j : Fin 2 => j.succ.val ≠ 2 → P j.succ)).trans ((congrArg₂ And
      (@arrow B ((1:Nat)≠2) ⟨fun e => Nat.noConfusion (Nat.succ.inj e)⟩)
      ((final_value fn small (fun j => j.succ.succ.val ≠ 2 → C)).trans (terminal neg emptyFn 2 C))).trans (unit B))))
  exact (swap del arrow small finite fn emptyFn neg unit (A ∧ B) C).trans
    (((lastIndex del arrow fn neg emptyFn 3 2 P).trans (congrArg (And C) right)).symm.trans left)


def blank : Prop := ∀ P : Prop, (P → ¬False) = (¬False)

theorem blank_rule (cut : raw27.{1}) (small : raw15.{1}) (arr : raw15.{0})
    (del : erase.{1}) (fin : raw24) (fn : raw23.{1,1}) (ar : raw23.{0,1})
    (neg : negativeEquality.{0}) : blank := by
  have unit := right small del neg ar
  have left (P : Prop) := (swap del arr small fin fn ar neg unit (¬False) P).trans (unit P)
  intro P
  exact (left _).symm.trans (absorb cut arr small (¬False) P)

theorem vacant (b : blank) (ar : raw23.{0,1}) {Q : Prop} (no : ¬Q) (P : Prop) :
    (Q → P) = (¬False) := by
  have ext : pointwise.{0,1} := logic23obstruction.mp (function_logical ar)
  have div : (Q → P) = (Q → ¬False) := quantified ext (fun q => (no q).elim)
  exact div.trans (b Q)

theorem domain (d : splitEq.{0}) (b : blank) (arr : raw15.{0}) (ar : raw23.{0,1})
    {Q R : Prop} (eq : Q ↔ R) (P : Prop) : (Q → P) = (R → P) :=
  branch d Q
    (fun q => (@arr P Q ⟨q⟩).trans (@arr P R ⟨eq.mp q⟩).symm)
    (fun nq => (vacant b ar nq P).trans (vacant b ar (fun r => nq (eq.mpr r)) P).symm)

/-- Arbitrary guard extraction from the unguarded deletion law.
    Splitting any proposition here is legitimate because the goal
    itself is equality of two propositions. -/
theorem extraction (d : splitEq.{0}) (b : blank) (arr : raw15.{0}) (ar : raw23.{0,1})
    (neg : negativeEquality.{0}) (fin : raw24) (small : raw15.{1}) (f : raw23.{1,1})
    (sm : erase.{1}) (del : erase.{u}) (ext : pointwise.{u,1}) : raw27.{u} := by
  have unit := right small sm neg ar
  have op : raw28 := assoc sm arr small fin f ar neg unit
  intro α p q a
  let F : α → Prop := fun i => (i=a ∨ q i) → p i
  let G : α → Prop := fun i => q i → p i
  have tail : (∀ i, i≠a → F i) = (∀ i, i≠a → G i) := by
    apply quantified ext
    intro i
    apply branch d (i=a)
    · intro e
      subst i
      exact (terminal_eq neg ar a (F a)).trans (terminal_eq neg ar a (G a)).symm
    intro ne
    apply congrArg (fun t => i≠a → t)
    exact domain d b arr ar
      (show (i=a ∨ q i) ↔ q i from ⟨fun v => v.resolve_left ne, Or.inr⟩) _
  have absorb' : (p a ∧ G a) = p a := by
    apply branch d (q a)
    · intro yes
      exact (congrArg (And (p a)) (@arr (p a) (q a) ⟨yes⟩)).trans (duplicate small fin _)
    intro no
    exact (congrArg (And (p a)) (vacant b ar no _)).trans (unit _)
  have first : F a = p a := @arr (p a) _ ⟨.inl rfl⟩
  exact (del F a).trans ((congrArg₂ And first tail).trans
    ((congrArg (fun t => t ∧ ∀ i, i≠a → G i) absorb'.symm).trans
      ((@op (p a) (G a) _).trans (congrArg (And (p a)) (del G a).symm))))

end Concise.Extraction
