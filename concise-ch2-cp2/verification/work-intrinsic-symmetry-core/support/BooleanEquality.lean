namespace Concise.Front

universe u_1 u_2
section
variable {A : Type u_1} {B : Type u_2} {l r : List A}

variable [BEq A] [LawfulBEq A]

theorem booleanMiss {a b : A} (h : a ≠ b) : (a == b) = false := by
  cases e : (a == b) with
  | false => rfl
  | true => exact (h (eq_of_beq e)).elim

theorem boolSplit (a b : A) : a=b ∨ a≠b := by
  cases e : (a==b) with
  | true => exact .inl (eq_of_beq e)
  | false =>
    refine .inr ?_
    intro h
    subst b
    exact Bool.noConfusion (e.symm.trans (beq_self_eq_true _))

theorem boolEraseHit (a b : A) (e : b = a) (t : List A) : (b::t).erase a = t := by
  subst b
  change (match (a == a) with | true => t | false => a :: t.erase a) = _
  rw [beq_self_eq_true a]

theorem boolEraseMiss (a b : A) (e : b ≠ a) (t : List A) : (b::t).erase a = b :: t.erase a := by
  change (match (b == a) with | true => t | false => b :: t.erase a) = _
  rw [booleanMiss e]

theorem boolErasingPerm (a : A) (h : l.Perm r) : (l.erase a).Perm (r.erase a) := by
  induction h with
  | nil => exact .nil
  | cons b p ih =>
    rcases boolSplit b a with e|e
    · rw [boolEraseHit a b e,boolEraseHit a b e]; exact p
    rw [boolEraseMiss a b e,boolEraseMiss a b e]; exact .cons b ih
  | swap x y t =>
    rcases boolSplit x a with e|e
    · rcases boolSplit y a with q|q
      · rw [e,q]
      rw [boolEraseMiss a y q,boolEraseHit a x e,boolEraseHit a x e]
    rcases boolSplit y a with q|q
    · rw [boolEraseHit a y q,boolEraseMiss a x e,boolEraseHit a y q]
    rw [boolEraseMiss a y q,boolEraseMiss a x e,boolEraseMiss a x e,boolEraseMiss a y q]
    exact .swap x y _
  | trans _ _ i j => exact .trans i j

omit [LawfulBEq A] in
theorem boolContainsStep (a b : A) (t : List A) :
    (b::t).contains a = ((a == b) || t.contains a) := by
  change (match (a == b) with | true => true | false => t.contains a) = _
  cases (a == b) <;> rfl

omit [LawfulBEq A] in
theorem boolContainsPerm (a : A) (h : l.Perm r) : l.contains a = r.contains a := by
  induction h with
  | nil => rfl
  | cons b _ ih => rw [boolContainsStep,boolContainsStep,ih]
  | swap b c t =>
    rw [boolContainsStep,boolContainsStep,boolContainsStep,boolContainsStep]
    cases (a == b) <;> cases (a == c) <;> rfl
  | trans _ _ i j => exact i.trans j

omit [LawfulBEq A] in
theorem boolInsertPerm (a : A) (h : l.Perm r) : (l.insert a).Perm (r.insert a) := by
  unfold List.insert
  rw [boolContainsPerm a h]
  cases r.contains a
  · exact .cons a h
  · exact h

theorem boolInsertSwap (a b : A) (t : List A) :
    ((t.insert a).insert b).Perm ((t.insert b).insert a) := by
  rcases boolSplit a b with e|e
  · subst a; exact .refl _
  unfold List.insert
  cases j : t.contains a <;> cases k : t.contains b
  · change (if (a::t).contains b then a::t else b::a::t).Perm
      (if (b::t).contains a then b::t else a::b::t)
    rw [boolContainsStep,boolContainsStep,booleanMiss e,booleanMiss (Ne.symm e)]
    rw [k,j]; exact .swap _ _ _
  · change (if (a::t).contains b then a::t else b::a::t).Perm (t.insert a)
    rw [boolContainsStep,k,booleanMiss (Ne.symm e)]; unfold List.insert; rw [j]; exact .refl _
  · change (t.insert b).Perm (if (b::t).contains a then b::t else a::b::t)
    rw [boolContainsStep,j,booleanMiss e]; unfold List.insert; rw [k]; exact .refl _
  · change (t.insert b).Perm (t.insert a)
    unfold List.insert; rw [j,k]; exact .refl _

theorem boolUnionFirst (h : l.Perm r) (t : List A) : (l.union t).Perm (r.union t) := by
  induction h with
  | nil => exact .refl _
  | cons a _ ih => exact boolInsertPerm a ih
  | swap a b w => exact boolInsertSwap a b (w.union t)
  | trans _ _ i j => exact .trans i j

omit [LawfulBEq A] in
theorem boolUnionSecond (t : List A) (h : l.Perm r) : (t.union l).Perm (t.union r) := by
  induction t with
  | nil => exact h
  | cons a _ ih => exact boolInsertPerm a ih

end
theorem permGeneralErase : oldType% List.Perm.erase := by
  intro A a h x l r p
  exact boolErasingPerm x p

theorem permGeneralInsert : oldType% List.Perm.insert := by
  intro A a h x l r p
  exact boolInsertPerm x p

theorem permGeneralLeft : oldType% List.Perm.union_left := by
  intro A l r a h t p
  exact boolUnionSecond t p

theorem permGeneralRight : oldType% List.Perm.union_right := by
  intro A l r a h t p
  exact boolUnionFirst p t

theorem permGeneralUnion : oldType% List.Perm.union := by
  intro A a h l r x y p q
  exact (boolUnionFirst p x).trans (boolUnionSecond r q)

end Concise.Front
