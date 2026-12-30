import ReturnFiniteRules

/-!
A literal test for universal quantification. All rules used below are
parameters. The only imported module itself imports Init.
-/
set_option autoImplicit false
set_option genInjectivity false

namespace Concise.MixedRows

/- There are passing and failing observations outside each finite list. -/
def persistent {A : Type} (p : A → Prop) : Prop :=
  ∀ xs : List A, (∃ a, a ∉ xs ∧ p a) ∧ (∃ b, b ∉ xs ∧ ¬p b)

/- The restricted test. The family of labels comes with one section. -/
def tailTest : Prop :=
  ∀ {A : Type} {B : A → Type} (s : ∀ x, B x) (p : A → Prop),
    (∀ x, p x = (s x = s x) ∨ p x = False) → persistent p →
    ∃ xs : List A, (∀ x, x ∉ xs → p x) = False

variable
  (proof : ∀ {b : Prop} (A : Prop) [Nonempty A], (∀ _ : A, b) = b)
  (small : ∀ {b : Prop} (A : Type) [Nonempty A], (∀ _ : A, b) = b)
  (ext : ∀ {A : Type} {f g : A → Prop}, (∀ a, f a = g a) → f = g)
  (insert : ∀ {A : Type} {p q : A → Prop} {a : A},
    (∀ x, x=a ∨ q x → p x) = (p a ∧ ∀ x, q x → p x))
  (casesP : ∀ P : Prop, P ∨ ¬P)
  (maps : ∀ {A : Type} {B : A → Type} (f : ∀ a, B a), (f=f) = (∀ a, f a=f a))

theorem failed {P : Prop} {T : Type} {t : T} (lab : P = (t=t) ∨ P = False)
    (no : ¬P) : P = False :=
  lab.elim (fun yes => (no (Eq.mpr yes rfl)).elim) id

include proof ext insert in
theorem factor {A : Type} (p : A → Prop) (a : A) :
    (∀ x, p x) = (p a ∧ ∀ x, p x) := by
  refine Eq.trans ?_ ((@insert A p (fun _ => True) a).trans ?_)
  · apply congrArg (fun f : A → Prop => ∀ x, f x)
    apply ext
    intro x
    exact (@proof _ (x=a ∨ True) ⟨.inr trivial⟩).symm
  apply congrArg (And (p a))
  apply congrArg (fun f : A → Prop => ∀ x, f x)
  apply ext
  intro x
  exact @proof _ True ⟨trivial⟩

/- Insertion along a finite list leaves the original guard on the tail.
    Coverage is unnecessary. Repeated indices are permitted. -/
include proof small ext insert casesP in
theorem guarded {A : Type} (p q : A → Prop) (xs : List A) :
    (∀ x, x ∈ xs ∨ q x → p x) =
      xs.foldr (fun x r => p x ∧ r) (∀ x, q x → p x) := by
  induction xs with
  | nil =>
    apply congrArg (fun f : A → Prop => ∀ x, f x)
    apply ext
    intro x
    apply FiniteRules.sameGuard proof small ext insert casesP
    exact ⟨fun h => h.elim (fun t => nomatch t) id, Or.inr⟩
  | cons a xs ih =>
    refine Eq.trans ?_ ((@insert A p (fun x => x ∈ xs ∨ q x) a).trans (congrArg (And (p a)) ih))
    apply congrArg (fun f : A → Prop => ∀ x, f x)
    apply ext
    intro x
    apply FiniteRules.sameGuard proof small ext insert casesP
    constructor
    · rintro (hit|h)
      · cases hit with
        | head => exact .inl rfl
        | tail _ t => exact .inr (.inl t)
      exact .inr (.inr h)
    rintro (rfl|t|h)
    · exact .inl (.head _)
    · exact .inl (.tail _ t)
    exact .inr h

include proof small ext insert casesP in
theorem covered {A : Type} (p q : A → Prop) (xs : List A)
    (cov : ∀ x, x ∈ xs ∨ q x) :
    (∀ x, p x) = xs.foldr (fun x r => p x ∧ r) (∀ x, q x → p x) := by
  refine Eq.trans ?_ (guarded proof small ext insert casesP p q xs)
  apply congrArg (fun f : A → Prop => ∀ x, f x)
  apply ext
  intro x
  exact (@proof _ _ ⟨cov x⟩).symm

/- An inhabited guard missing at most finitely many entries. Extract a
    failed observation. Each extra copy of False then leaves the tail fixed. -/
include proof small ext insert casesP in
theorem cofinite {A : Type} (q : A → Prop) (a : A) (hit : q a)
    (xs : List A) (cov : ∀ x, x ∈ xs ∨ q x) :
    (∀ x, q x → False) = False := by
  let t := ∀ x, q x → False
  have step : (False ∧ t) = t :=
    (congrArg (fun r => r ∧ t) (@proof False (q a) ⟨hit⟩).symm).trans
      (factor proof ext insert (fun x => q x → False) a).symm
  have fold (ys : List A) : ys.foldr (fun _ r => False ∧ r) t = t := by
    induction ys with
    | nil => rfl
    | cons _ _ ih => exact (congrArg (And False) ih).trans step
  exact (fold xs).symm.trans
    ((covered proof small ext insert casesP (fun _ => False) q xs cov).symm.trans
      (@small False A ⟨a⟩))

/- On the passing entries we can substitute the section's own labels.
    At a failure the guard is refuted, so its consequent is immaterial. -/
include ext in
theorem positiveTail {A : Type} {B : A → Type} (s : ∀ x, B x) (p : A → Prop)
    (lab : ∀ x, p x = (s x = s x) ∨ p x = False) :
    (∀ x, p x → p x) = (∀ x, p x → s x = s x) := by
  apply congrArg (fun f : A → Prop => ∀ x, f x)
  apply ext
  intro x
  cases lab x with
  | inl yes => exact congrArg (fun Q => p x → Q) yes
  | inr bad => exact FiniteRules.vacant ext (fun h => Eq.mp bad h) _ _

/- A finite list of pairs misses both observations at some index. -/
theorem fresh (xs : List (Nat × Bool)) : ∃ n : Nat, ∀ b : Bool, (n,b) ∉ xs := by
  have bound : ∃ m : Nat, ∀ u ∈ xs, u.1 ≤ m := by
    induction xs with
    | nil => exact ⟨0,fun _ h => nomatch h⟩
    | cons a ys ih =>
      obtain ⟨m,h⟩ := ih
      refine ⟨a.1 + m,?_⟩
      intro u t
      cases t with
      | head => exact Nat.le_add_right a.1 m
      | tail _ w => exact Nat.le_trans (h u w) (Nat.le_add_left m a.1)
  obtain ⟨m,h⟩ := bound
  exact ⟨m+1,fun b t => Nat.lt_irrefl m (h (m+1,b) t)⟩

/- A fixed repeating row extracts the absorption rule for every diagonal.
    Only insertion, proof-domain constants and map extensionality are needed
    in addition to the value of that row. -/
include proof ext insert in
theorem absorbOfTail (test : tailTest) {T : Type} (t : T) :
    ((t=t) ∧ False) = False := by
  let p : Nat × Bool → Prop := fun x => Bool.rec False (t=t) x.2
  have lab : ∀ x, p x = (t=t) ∨ p x = False := by
    rintro ⟨_,b⟩
    cases b
    · exact .inr rfl
    exact .inl rfl
  have both : persistent p := by
    intro xs
    obtain ⟨n,h⟩ := fresh xs
    exact ⟨⟨(n,true),h true,rfl⟩,⟨(n,false),h false,fun w => w⟩⟩
  obtain ⟨xs,z⟩ := @test (Nat × Bool) (fun _ => T) (fun _ => t) p lab both
  obtain ⟨n,h⟩ := fresh xs
  have step := factor proof ext insert (fun x => x ∉ xs → p x) (n,true)
  have first : ((n,true) ∉ xs → p (n,true)) = (t=t) :=
    @proof (t=t) ((n,true) ∉ xs) ⟨h true⟩
  exact (congrArg (fun P => P ∧ False) first.symm).trans
    ((congrArg (And ((n,true) ∉ xs → p (n,true))) z.symm).trans (step.symm.trans z))

include proof small insert in
theorem repeatFalse : (False ∧ False) = False :=
  (congrArg (And False) (@proof False True ⟨trivial⟩).symm).trans
    (FiniteRules.single proof small insert False True).symm

/- Insert three points directly. The residual row has a refuted guard
    on an inhabited domain, so the rule for an empty list is unnecessary. -/
include proof small ext insert in
theorem associate {P Q R : Prop} : ((P ∧ Q) ∧ R) = (P ∧ (Q ∧ R)) := by
  let p : Option Bool → Prop
    | none => P
    | some false => Q
    | some true => R
  have tail : (∀ x, False → p x) = (¬False) := by
    refine Eq.trans ?_ (@small (¬False) (Option Bool) ⟨none⟩)
    apply congrArg (fun f : Option Bool → Prop => ∀ x, f x)
    apply ext
    intro x
    exact FiniteRules.vacant ext (fun h => h) _ _
  have three (a b c : Option Bool) (cov : ∀ x, x=a ∨ x=b ∨ x=c ∨ False) :
      (∀ x, p x) = (p a ∧ (p b ∧ p c)) := by
    refine Eq.trans ?_ ((@insert _ p (fun x => x=b ∨ x=c ∨ False) a).trans ?_)
    · apply congrArg (fun f : Option Bool → Prop => ∀ x, f x)
      apply ext
      intro x
      exact (@proof (p x) _ ⟨cov x⟩).symm
    apply congrArg (And (p a))
    refine (@insert _ p (fun x => x=c ∨ False) b).trans ?_
    apply congrArg (And (p b))
    exact (@insert _ p (fun _ => False) c).trans
      ((congrArg (And (p c)) tail).trans (FiniteRules.unitRight proof small ext insert _))
  refine (FiniteRules.exchange proof small ext insert _ _).trans
    ((three (some true) none (some false) ?_).symm.trans (three none (some false) (some true) ?_))
  · rintro (_|(_|_))
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
    exact .inl rfl
  rintro (_|(_|_))
  · exact .inl rfl
  · exact .inr (.inl rfl)
  exact .inr (.inr (.inl rfl))

/- In the presence of a failed entry every finite prefix can be erased.
    No assumption about the value of the remaining row is required. -/
include proof small ext insert in
theorem foldAbsorb
    (ab : ∀ {T : Type} (t : T), ((t=t) ∧ False) = False)
    {A : Type} {B : A → Type} (s : ∀ x, B x) (p : A → Prop)
    (lab : ∀ x, p x = (s x = s x) ∨ p x = False)
    (q : Prop) (xs : List A) :
    (xs.foldr (fun x r => p x ∧ r) q ∧ False) = (q ∧ False) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have step : (p a ∧ False) = False := by
      cases lab a with
      | inl yes => exact (congrArg (fun P => P ∧ False) yes).trans (ab (s a))
      | inr bad =>
        refine (congrArg (fun P => P ∧ False) bad).trans ?_
        exact repeatFalse proof small insert
    let t := xs.foldr (fun x r => p x ∧ r) q
    refine (congrArg (fun v => v ∧ False) (FiniteRules.exchange proof small ext insert (p a) t)).trans ?_
    exact (associate proof small ext insert).trans ((congrArg (And t) step).trans ih)

/- With a failing entry, appending False preserves the universal.
    Rotate the conjunction once to expose that factor. -/
include proof small ext insert in
theorem expose {A : Type} (p : A → Prop) (b : A) (bad : p b = False) :
    (∀ x, p x) = ((∀ x, p x) ∧ False) :=
  (factor proof ext insert p b).trans
    ((congrArg (fun P => P ∧ ∀ x, p x) bad).trans
      (FiniteRules.exchange proof small ext insert _ _))

include proof small ext insert casesP in
theorem restore
    (ab : ∀ {T : Type} (t : T), ((t=t) ∧ False) = False)
    {A : Type} {B : A → Type} (s : ∀ x, B x) (p : A → Prop)
    (lab : ∀ x, p x = (s x = s x) ∨ p x = False)
    (b : A) (bad : p b = False) (xs : List A) (q : A → Prop)
    (cov : ∀ x, x ∈ xs ∨ q x) (base : ((∀ x, q x → p x) ∧ False) = False) :
    (∀ x, p x) = False := by
  exact (expose proof small ext insert p b bad).trans
    ((congrArg (fun P => P ∧ False) (covered proof small ext insert casesP p q xs cov)).trans
      ((foldAbsorb proof small ext insert ab s p lab _ xs).trans base))

/- Restore the all-diagonal row using exactly the same finite cover.
    Its full universal is the diagonal of the original section. -/
include proof small ext insert casesP maps in
theorem finiteFailures
    (ab : ∀ {T : Type} (t : T), ((t=t) ∧ False) = False)
    {A : Type} {B : A → Type} (s : ∀ x, B x) (p : A → Prop)
    (lab : ∀ x, p x = (s x = s x) ∨ p x = False)
    (b : A) (bad : p b = False) (xs : List A) (cov : ∀ x, x ∈ xs ∨ p x) :
    (∀ x, p x) = False := by
  let d := fun x => s x = s x
  have eq := covered proof small ext insert casesP d p xs cov
  have drop := foldAbsorb proof small ext insert ab s d (fun _ => .inl rfl)
    (∀ x, p x → d x) xs
  refine restore proof small ext insert casesP ab s p lab b bad xs p cov ?_
  refine (congrArg (fun v => v ∧ False) (positiveTail ext s p lab)).trans ?_
  exact drop.symm.trans ((congrArg (fun v => v ∧ False) (eq.symm.trans (maps s).symm)).trans (ab s))

include proof small ext insert casesP in
theorem finiteSuccesses
    (ab : ∀ {T : Type} (t : T), ((t=t) ∧ False) = False)
    {A : Type} {B : A → Type} (s : ∀ x, B x) (p : A → Prop)
    (lab : ∀ x, p x = (s x = s x) ∨ p x = False)
    (b : A) (bad : p b = False) (xs : List A) (cov : ∀ x, x ∈ xs ∨ ¬p x) :
    (∀ x, p x) = False := by
  have tail : (∀ x, ¬p x → p x) = False := by
    refine Eq.trans ?_ (cofinite proof small ext insert casesP (fun x => ¬p x)
      b (fun h => Eq.mp bad h) xs cov)
    apply congrArg (fun f : A → Prop => ∀ x, f x)
    apply ext
    intro x
    cases casesP (p x) with
    | inl yes => exact FiniteRules.vacant ext (fun h => h yes) _ _
    | inr no => exact congrArg (fun P => ¬p x → P) (failed (lab x) no)
  have base : ((∀ x, ¬p x → p x) ∧ False) = False :=
    (congrArg (fun P => P ∧ False) tail).trans (repeatFalse proof small insert)
  exact restore proof small ext insert casesP ab s p lab b bad xs (fun x => ¬p x) cov base

/- When neither side fits in a finite list, both occur beyond every list. -/
include casesP in
theorem outside {A : Type} {p : A → Prop}
    (nf : ¬∃ xs : List A, ∀ x, x ∈ xs ∨ p x)
    (ns : ¬∃ xs : List A, ∀ x, x ∈ xs ∨ ¬p x) : persistent p := by
  have miss {q : A → Prop} (h : ¬∃ xs : List A, ∀ x, x ∈ xs ∨ q x)
      (xs : List A) : ∃ x, x ∉ xs ∧ ¬q x := by
    cases casesP (∃ x, x ∉ xs ∧ ¬q x) with
    | inl yes => exact yes
    | inr no =>
      apply False.elim
      apply h
      refine ⟨xs,?_⟩
      intro x
      cases casesP (x ∈ xs) with
      | inl hit => exact .inl hit
      | inr absent =>
        cases casesP (q x) with
        | inl yes => exact .inr yes
        | inr bad => exact (no ⟨x,absent,bad⟩).elim
  intro xs
  obtain ⟨a,ha,pos⟩ := miss ns xs
  have yes : p a := (casesP (p a)).elim id (fun n => (pos n).elim)
  exact ⟨⟨a,ha,yes⟩,miss nf xs⟩

/- The reverse implication, including the all-failed case. -/
include proof small ext insert casesP maps in
theorem recover (test : tailTest) {A : Type} {B : A → Type}
    (s : ∀ x, B x) (p : A → Prop) (lab : ∀ x, p x = (s x = s x) ∨ p x = False)
    (b : A) (bad : p b = False) : (∀ x, p x) = False := by
  have ab : ∀ {T : Type} (t : T), ((t=t) ∧ False) = False :=
    fun {_} t => absorbOfTail proof ext insert test t
  cases casesP (∃ xs : List A, ∀ x, x ∈ xs ∨ p x) with
  | inl f =>
    obtain ⟨xs,cov⟩ := f
    exact finiteFailures proof small ext insert casesP maps ab s p lab b bad xs cov
  | inr nf =>
    cases casesP (∃ xs : List A, ∀ x, x ∈ xs ∨ ¬p x) with
    | inl u =>
      obtain ⟨xs,cov⟩ := u
      exact finiteSuccesses proof small ext insert casesP ab s p lab b bad xs cov
    | inr ns =>
      obtain ⟨xs,z⟩ := test s p lab (outside casesP nf ns)
      exact restore proof small ext insert casesP ab s p lab b bad xs
        (fun x => x ∉ xs) (fun x => casesP (x ∈ xs))
        ((congrArg (fun P => P ∧ False) z).trans (repeatFalse proof small insert))

/- The original test gives the empty deletion. -/
include proof ext in
theorem restrictTest
    (orig : ∀ {A : Type} {B : A → Type} (s : ∀ x, B x) (p : A → Prop),
      (∀ x, p x = (s x = s x) ∨ p x = False) → (∃ a, p a) →
        (∃ b, p b = False) → (∀ x, p x) = False) : tailTest := by
  intro A B s p lab both
  obtain ⟨⟨a,_,yes⟩,⟨b,_,no⟩⟩ := both []
  refine ⟨[],Eq.trans ?_ (orig s p lab ⟨a,yes⟩ ⟨b,failed (lab b) no⟩)⟩
  apply congrArg (fun f : A → Prop => ∀ x, f x)
  apply ext
  intro x
  exact @proof _ (x ∉ ([] : List A)) ⟨fun h => nomatch h⟩

/- The logical statement for
    every deletion follows directly from the surviving failure. -/
theorem tailIff {A : Type} {p : A → Prop} (both : persistent p) (xs : List A) :
    (∀ x, x ∉ xs → p x) ↔ False := by
  obtain ⟨b,free,no⟩ := (both xs).2
  exact ⟨fun h => no (h b free),fun h => h.elim⟩

#print axioms persistent
#print axioms tailTest
#print axioms failed
#print axioms factor
#print axioms guarded
#print axioms covered
#print axioms cofinite
#print axioms positiveTail
#print axioms fresh
#print axioms absorbOfTail
#print axioms repeatFalse
#print axioms associate
#print axioms foldAbsorb
#print axioms expose
#print axioms restore
#print axioms finiteFailures
#print axioms finiteSuccesses
#print axioms outside
#print axioms recover
#print axioms restrictTest
#print axioms tailIff

end Concise.MixedRows
