import Init

/-!
Literal equalities at the historical universe instances.

These proofs are conditional on selected earlier simplification rules. In
particular, universal quantification over an inhabited domain is tested
separately for domains in Prop and in Type.
-/

set_option autoImplicit false
set_option genInjectivity false
namespace Concise.FiniteRules

variable
  (proof : ∀ {b : Prop} (A : Prop) [Nonempty A], (∀ _ : A, b) = b)
  (small : ∀ {b : Prop} (A : Type) [Nonempty A], (∀ _ : A, b) = b)
  (ext : ∀ {A : Type} {f g : A → Prop}, (∀ a, f a = g a) → f = g)
  (insert : ∀ {A : Type} {p q : A → Prop} {a : A},
    (∀ x, x=a ∨ q x → p x) = (p a ∧ ∀ x, q x → p x))
  (casesP : ∀ P : Prop, P ∨ ¬ P)

include ext in
theorem vacant {A : Prop} (no : ¬A) (P Q : Prop) : (A → P) = (A → Q) :=
  congrArg (fun f : PLift A → Prop => ∀ a : A, f ⟨a⟩)
    (ext (f:=fun _ => P) (g:=fun _ => Q) (fun a => (no a.down).elim))

include proof small insert in
theorem single (P Q : Prop) : P = (P ∧ (Q → P)) :=
  (@proof P (() = () ∨ Q) ⟨.inl rfl⟩).symm.trans
    ((@small _ Unit ⟨()⟩).symm.trans
      ((@insert Unit (fun _ => P) (fun _ => Q) ()).trans
        (congrArg (And P) (@small _ Unit ⟨()⟩))))

include proof small ext insert in
theorem unitRight (P : Prop) : (P ∧ ¬False) = P :=
  (congrArg (And P) (vacant ext (A:=False) (fun h => h) False P)).trans
    (single proof small insert P False).symm

include proof small ext insert in
theorem two (p : Bool → Prop) (a b : Bool) (cover : ∀ x, x=a ∨ x=b) :
    (∀ x, p x) = (p a ∧ p b) := by
  have lhs : (∀ x, p x) = (∀ x, x=a ∨ (x=b ∨ False) → p x) := by
    apply congrArg (fun f : Bool → Prop => ∀ x, f x)
    apply ext
    intro x
    apply Eq.symm
    exact @proof _ _ ⟨(cover x).elim Or.inl (fun eq => .inr (.inl eq))⟩
  have rhs : (∀ x, False → p x) = (¬False) :=
    (congrArg (fun f : Bool → Prop => ∀ x, f x)
      (ext (f:=fun x => False → p x) (g:=fun _ => ¬False)
        (fun x => vacant ext (fun h => h) _ _))).trans (@small _ Bool ⟨a⟩)
  refine lhs.trans ((@insert Bool p (fun x => x=b ∨ False) a).trans ?_)
  apply congrArg (And (p a))
  exact (@insert Bool p (fun _ => False) b).trans
    ((congrArg (And (p b)) rhs).trans (unitRight proof small ext insert _))

include proof small ext insert in
theorem exchange (P Q : Prop) : (P ∧ Q) = (Q ∧ P) := by
  let q : Bool → Prop := fun b => Bool.rec P Q b
  have hit : ∀ b : Bool, b=false ∨ b=true := by
    intro b
    cases b
    · exact .inl rfl
    exact .inr rfl
  exact (two proof small ext insert q false true hit).symm.trans
    (two proof small ext insert q true false (fun b => (hit b).elim Or.inr Or.inl))

include proof small ext insert in
theorem absent {P : Prop} (no : ¬P) (Q : Prop) : (P → Q) = (¬False) :=
  (vacant ext no Q (¬False)).trans
    ((unitRight proof small ext insert (P → ¬False)).symm.trans
      ((exchange proof small ext insert _ _).trans
        (single proof small insert (¬False) P).symm))

include proof small ext insert casesP in
theorem sameGuard {P Q : Prop} (e : P ↔ Q) (R : Prop) : (P → R) = (Q → R) := by
  cases casesP P with
  | inl p => exact (@proof R P ⟨p⟩).trans (@proof R Q ⟨e.mp p⟩).symm
  | inr n =>
    exact (absent proof small ext insert n R).trans
      (absent proof small ext insert (fun q => n (e.mpr q)) R).symm


variable
  (empty : ∀ (A : Type) (f : A → Bool), (true=true) = (∀ x : A, x ∈ ([] : List A) → f x=true))

include proof small ext insert empty in
theorem top : (true=true) = (¬False) :=
  (empty Unit (fun _ => false)).trans
    ((congrArg (fun f : Unit → Prop => ∀ x, f x)
      (ext (f:=fun x => x ∈ ([] : List Unit) → false=true)
        (g:=fun _ => ¬False)
        (fun _ => absent proof small ext insert (fun h => nomatch h) _))).trans
          (@small _ Unit ⟨()⟩))

include proof small ext insert empty in
theorem emptyRow {A : Type} (p : A → Prop) :
    (∀ x : A, x ∈ ([] : List A) → p x) = (¬False) := by
  refine Eq.trans ?_ ((empty A (fun _ => false)).symm.trans
    (top proof small ext insert empty))
  apply congrArg (fun f : A → Prop => ∀ x, f x)
  apply ext
  exact fun _ => vacant ext (fun h => nomatch h) _ _

include proof small ext insert casesP in
theorem nextRow {A : Type} (p : A → Prop) (a : A) (xs : List A) :
    (∀ x ∈ a::xs, p x) = (p a ∧ ∀ x ∈ xs, p x) := by
  refine Eq.trans ?_ (@insert A p (fun x => x ∈ xs) a)
  apply congrArg (fun f : A → Prop => ∀ x, f x)
  apply ext
  intro x
  apply sameGuard proof small ext insert casesP
  constructor
  · intro hit
    cases hit with
    | head => exact .inl rfl
    | tail _ t => exact .inr t
  rintro (rfl|h)
  · exact .head _
  exact .tail _ h

include proof small ext insert casesP empty in
theorem listRow {A : Type} (p : A → Prop) (xs : List A) :
    (∀ x ∈ xs, p x) = xs.foldr (fun x r => p x ∧ r) (¬False) := by
  induction xs with
  | nil => exact emptyRow proof small ext insert empty p
  | cons a xs ih =>
    exact (nextRow proof small ext insert casesP p a xs).trans (congrArg (And (p a)) ih)

include proof small ext insert casesP empty in
theorem coverRow {A : Type} (p : A → Prop) (xs : List A) (cover : ∀ x, x ∈ xs) :
    (∀ x, p x) = xs.foldr (fun x r => p x ∧ r) (¬False) := by
  refine Eq.trans ?_ (listRow proof small ext insert casesP empty p xs)
  apply congrArg (fun f : A → Prop => ∀ x, f x)
  apply ext
  intro x
  exact (@proof (p x) (x ∈ xs) ⟨cover x⟩).symm

theorem rowMap {A B : Type} (p : B → Prop) (f : A → B) (xs : List A) :
    (xs.map f).foldr (fun y r => p y ∧ r) (¬False) =
    xs.foldr (fun x r => p (f x) ∧ r) (¬False) := by
  induction xs with
  | nil => rfl
  | cons x t ih => exact congrArg (And (p (f x))) ih

theorem mapHit {A B : Type} (f : A → B) {x : A} {xs : List A} (hit : x ∈ xs) :
    f x ∈ xs.map f := by
  induction hit with
  | head => exact .head _
  | tail _ _ ih => exact .tail _ ih

theorem coverFin (n : Nat) : ∃ xs : List (Fin n), ∀ x, x ∈ xs := by
  induction n with
  | zero => exact ⟨[],fun x => Fin.elim0 x⟩
  | succ n ih =>
    obtain ⟨xs,h⟩ := ih
    refine ⟨⟨0,Nat.zero_lt_succ n⟩ :: xs.map Fin.succ,?_⟩
    rintro ⟨m,lt⟩
    cases m with
    | zero => exact .head _
    | succ m =>
      exact .tail _ (mapHit Fin.succ (h ⟨m,Nat.lt_of_succ_lt_succ lt⟩))

include proof small ext insert casesP empty in
theorem finite {n : Nat} {p : Fin (n+1) → Prop} :
    (∀ i, p i) = (p ⟨0,Nat.zero_lt_succ n⟩ ∧ ∀ i : Fin n, p i.succ) := by
  obtain ⟨xs,cover⟩ := coverFin n
  let head : Fin (n+1) := ⟨0,Nat.zero_lt_succ n⟩
  have all : ∀ i : Fin (n+1), i ∈ head :: xs.map Fin.succ := by
    rintro ⟨m,lt⟩
    cases m with
    | zero => exact .head _
    | succ m => exact .tail _ (mapHit Fin.succ (cover ⟨m,Nat.lt_of_succ_lt_succ lt⟩))
  refine (coverRow proof small ext insert casesP empty p _ all).trans ?_
  apply congrArg (And (p head))
  exact (rowMap p Fin.succ xs).trans
    (coverRow proof small ext insert casesP empty (fun i => p i.succ) xs cover).symm

include proof small ext insert casesP empty in
theorem three (A : Type) (p : A → Prop) (a b c : A)
    (cover : ∀ x, x ∈ [a,b,c]) :
    (∀ x, p x) = (p a ∧ (p b ∧ p c)) :=
  (coverRow proof small ext insert casesP empty p _ cover).trans
    (congrArg (And (p a)) (congrArg (And (p b)) (unitRight proof small ext insert (p c))))

include proof small ext insert casesP empty in
theorem associate {P Q R : Prop} : ((P ∧ Q) ∧ R) = (P ∧ (Q ∧ R)) := by
  let p : Option Bool → Prop
    | none => P
    | some false => Q
    | some true => R
  have l : ∀ x, x ∈ [some true,none,some false] := by
    rintro (_|(_|_))
    · exact .tail _ (.head _)
    · exact .tail _ (.tail _ (.head _))
    exact .head _
  have r : ∀ x, x ∈ [none,some false,some true] := by
    rintro (_|(_|_))
    · exact .head _
    · exact .tail _ (.head _)
    exact .tail _ (.tail _ (.head _))
  exact (exchange proof small ext insert _ _).trans
    ((three proof small ext insert casesP empty _ p _ _ _ l).symm.trans
      (three proof small ext insert casesP empty _ p _ _ _ r))

include proof small ext insert casesP in
theorem negative {P Q : Prop} : (¬(P ∨ Q)) = ((¬P) ∧ (¬Q)) := by
  have both : (False ∧ False) = False :=
    (congrArg (And False) (@proof False True ⟨.intro⟩).symm).trans
      (single proof small insert False True).symm
  cases casesP P with
  | inl p =>
    refine (@proof False (P ∨ Q) ⟨.inl p⟩).trans ?_
    cases casesP Q with
    | inl q =>
      exact both.symm.trans ((congrArg (And False) (@proof False Q ⟨q⟩).symm).trans
        (congrArg (fun X => X ∧ ¬Q) (@proof False P ⟨p⟩).symm))
    | inr nq =>
      exact (@proof False P ⟨p⟩).symm.trans
        ((unitRight proof small ext insert _).symm.trans
          (congrArg (And (¬P)) (absent proof small ext insert nq False).symm))
  | inr np =>
    have e : P ∨ Q ↔ Q := ⟨fun h => h.elim (fun p => (np p).elim) id,.inr⟩
    exact (sameGuard proof small ext insert casesP e False).trans
      ((unitRight proof small ext insert _).symm.trans
        ((exchange proof small ext insert _ _).trans
          (congrArg (fun X => X ∧ ¬Q) (absent proof small ext insert np False).symm)))

include proof small ext insert empty in
theorem binary (x y : Bool) : ((x && y)=true) = (x=true ∧ y=true) := by
  have right (P : Prop) : (P ∧ true=true) = P :=
    (congrArg (And P) (top proof small ext insert empty)).trans
      (unitRight proof small ext insert P)
  cases x with
  | true => exact ((exchange proof small ext insert _ _).trans (right (y=true))).symm
  | false =>
    cases y with
    | true => exact (right _).symm
    | false =>
      exact (single proof small insert (false=true) True).trans
        (congrArg (And _) (@proof _ True ⟨.intro⟩))

include proof small ext insert casesP empty in
theorem listAll {A : Type} {p : A → Bool} {xs : List A} :
    (xs.all p=true) = (∀ x ∈ xs, p x=true) := by
  induction xs with
  | nil => exact empty A p
  | cons a xs ih =>
    exact (binary proof small ext insert empty (p a) (xs.all p)).trans
      ((congrArg (And (p a=true)) ih).trans
        (nextRow proof small ext insert casesP (fun x => p x=true) a xs).symm)

include proof small insert in
theorem proofInsert {A : Prop} {p q : A → Prop} {a : A} :
    (∀ x, x=a ∨ q x → p x) = (p a ∧ ∀ x, q x → p x) :=
  (@proof _ A ⟨a⟩).trans
    ((@proof (p a) (a=a ∨ q a) ⟨.inl rfl⟩).trans
      ((single proof small insert (p a) (q a)).trans
        (congrArg (And (p a)) (@proof _ A ⟨a⟩).symm)))

include proof small ext insert empty in
theorem leftUnit (P : Prop) : (true=true ∧ P) = P :=
  (exchange proof small ext insert _ P).trans
    ((congrArg (And P) (top proof small ext insert empty)).trans
      (unitRight proof small ext insert P))

include proof small ext insert empty in
theorem arrows :
    (¬ False)=(true=true) ∧ (False→true=true)=(true=true) ∧ ((true=true)→true=true)=(true=true) :=
  ⟨(top proof small ext insert empty).symm,
    (vacant ext (fun h => h) _ _).trans (top proof small ext insert empty).symm,
    @proof _ (true=true) ⟨rfl⟩⟩

#print axioms vacant
#print axioms single
#print axioms unitRight
#print axioms two
#print axioms exchange
#print axioms absent
#print axioms sameGuard
#print axioms top
#print axioms emptyRow
#print axioms nextRow
#print axioms listRow
#print axioms coverRow
#print axioms rowMap
#print axioms mapHit
#print axioms coverFin
#print axioms finite
#print axioms three
#print axioms associate
#print axioms negative
#print axioms binary
#print axioms listAll
#print axioms proofInsert
#print axioms leftUnit
#print axioms arrows

end Concise.FiniteRules
