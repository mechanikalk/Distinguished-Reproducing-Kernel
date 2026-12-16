namespace Concise.Front

universe u_1 u_2
section
variable {A : Type u_1} {B : Type u_2} {l r : List A}

theorem mappingPerm (f : A → B) (h : l.Perm r) : (l.map f).Perm (r.map f) := by
  induction h with
  | nil => exact .nil
  | cons a _ ih => exact .cons (f a) ih
  | swap a b t => exact .swap (f a) (f b) _
  | trans _ _ i j => exact .trans i j

variable [DecidableEq A]

theorem eraseHit (a b : A) (e : b = a) (t : List A) : (b::t).erase a = t := by
  subst b
  change (match decide (a=a) with | true => t | false => a :: t.erase a) = _
  rw [decide_eq_true rfl]

theorem eraseMiss (a b : A) (e : b ≠ a) (t : List A) : (b::t).erase a = b :: t.erase a := by
  change (match decide (b=a) with | true => t | false => b :: t.erase a) = _
  rw [decide_eq_false e]

theorem erasingPerm (a : A) (h : l.Perm r) : (l.erase a).Perm (r.erase a) := by
  induction h with
  | nil => exact .nil
  | cons b p ih =>
    by_cases e : b=a
    · rw [eraseHit a b e,eraseHit a b e]; exact p
    rw [eraseMiss a b e,eraseMiss a b e]; exact .cons b ih
  | swap x y t =>
    by_cases e : x=a
    · by_cases q : y=a
      · rw [e,q]
      rw [eraseMiss a y q,eraseHit a x e,eraseHit a x e]
    by_cases q : y=a
    · rw [eraseHit a y q,eraseMiss a x e,eraseHit a y q]
    rw [eraseMiss a y q,eraseMiss a x e,eraseMiss a x e,eraseMiss a y q]
    exact .swap x y _
  | trans _ _ i j => exact .trans i j

theorem containsStep (a b : A) (t : List A) :
    (b::t).contains a = (decide (a=b) || t.contains a) := by
  change (match decide (a=b) with | true => true | false => t.contains a) = _
  cases decide (a=b) <;> rfl

theorem containsPerm (a : A) (h : l.Perm r) : l.contains a = r.contains a := by
  induction h with
  | nil => rfl
  | cons b _ ih => rw [containsStep,containsStep,ih]
  | swap b c t =>
    rw [containsStep,containsStep,containsStep,containsStep]
    cases decide (a=b) <;> cases decide (a=c) <;> rfl
  | trans _ _ i j => exact i.trans j

theorem insertPerm (a : A) (h : l.Perm r) : (l.insert a).Perm (r.insert a) := by
  unfold List.insert
  rw [containsPerm a h]
  cases r.contains a
  · exact .cons a h
  · exact h

theorem insertSwap (a b : A) (t : List A) :
    ((t.insert a).insert b).Perm ((t.insert b).insert a) := by
  by_cases e : a=b
  · subst a; exact .refl _
  unfold List.insert
  cases j : t.contains a <;> cases k : t.contains b
  · change (if (a::t).contains b then a::t else b::a::t).Perm
      (if (b::t).contains a then b::t else a::b::t)
    rw [containsStep,containsStep,decide_eq_false e,decide_eq_false (Ne.symm e)]
    rw [k,j]; exact .swap _ _ _
  · change (if (a::t).contains b then a::t else b::a::t).Perm (t.insert a)
    rw [containsStep,k,decide_eq_false (Ne.symm e)]; unfold List.insert; rw [j]; exact .refl _
  · change (t.insert b).Perm (if (b::t).contains a then b::t else a::b::t)
    rw [containsStep,j,decide_eq_false e]; unfold List.insert; rw [k]; exact .refl _
  · change (t.insert b).Perm (t.insert a)
    unfold List.insert; rw [j,k]; exact .refl _

theorem unionFirst (h : l.Perm r) (t : List A) : (l.union t).Perm (r.union t) := by
  induction h with
  | nil => exact .refl _
  | cons a _ ih => exact insertPerm a ih
  | swap a b w => exact insertSwap a b (w.union t)
  | trans _ _ i j => exact .trans i j

theorem unionSecond (t : List A) (h : l.Perm r) : (t.union l).Perm (t.union r) := by
  induction t with
  | nil => exact h
  | cons a _ ih => exact insertPerm a ih

end
end Concise.Front
