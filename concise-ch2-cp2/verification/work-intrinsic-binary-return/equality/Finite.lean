namespace Concise.Tagged
open LogicalStrength HelperLogic
universe u v w

/-- The two factors can live on unrelated types. A dependent
    function on two elements packages their equality tests. -/
theorem conjunction (small : raw15.{1}) (finite : raw24) (fn : raw23.{1,u+1})
    (negative : negativeEquality.{u}) {α β : Type u} (a b : α) (c d : β)
    (no : ¬ (a=b ∧ c=d)) : (a=b ∧ c=d) = False := by
  let S : Nat → Type u := Nat.rec α (fun _ _ => β)
  let f : (i : Fin 2) → S i.val := fun i =>
    Nat.rec (motive := S) a (fun _ _ => c) i.val
  let g : (i : Fin 2) → S i.val := fun i =>
    Nat.rec (motive := S) b (fun _ _ => d) i.val
  have ne : f ≠ g := fun h => no
    ⟨congrArg (fun z : (i : Fin 2) → S i.val => z 0) h,
     congrArg (fun z : (i : Fin 2) → S i.val => z 1) h⟩
  have t : (f=g) = (a=b ∧ c=d) :=
    (@fn _ _ f g).trans ((@finite 1 (fun i => f i = g i)).trans
      (congrArg (And (a=b)) (@small (c=d) (Fin 1) ⟨0⟩)))
  exact t.symm.trans (negative ne)

theorem duplicate (small : raw15.{1}) (finite : raw24) (P : Prop) :
    (P ∧ P) = P := by
  have t := (@finite 1 (fun _ => P)).trans
    (congrArg (And P) (@small P (Fin 1) ⟨0⟩))
  exact t.symm.trans (@small P (Fin 2) ⟨0⟩)

theorem list_nil (small : raw15.{1}) (finite : raw24) (fn : raw23.{1,u+1})
    (negative : negativeEquality.{u}) : raw16.{u} := by
  intro α p q
  have h := @logic16 α p q
  have forced (no : ¬ (p=[] ∧ q=[])) : (p ++ q = []) = (p=[] ∧ q=[]) :=
    (negative (fun eq => no (h.mp eq))).trans
      (conjunction small finite fn negative p [] q [] no).symm
  cases p with
  | cons x s => exact forced (fun h => by cases h.1)
  | nil =>
    cases q with
    | cons y t => exact forced (fun h => by cases h.2)
    | nil => exact (duplicate small finite _).symm

/-- For any binary injection it suffices to treat reflexive equations. -/
theorem binary_rule (small : raw15.{1}) (finite : raw24) (fn : raw23.{1,u+1})
    (negative : negativeEquality.{u}) (split : splitEq.{u})
    {α β : Type u} (c : α → α → β)
    (inj : ∀ a b x y, c a b=c x y → a=x ∧ b=y)
    (self : ∀ a b, (c a b = c a b) = (a=a ∧ b=b))
    (a b x y : α) : (c a b = c x y) = (a=x ∧ b=y) := by
  have forced (no : ¬ (a=x ∧ b=y)) : (c a b = c x y) = (a=x ∧ b=y) :=
    (negative (fun eq => no (inj _ _ _ _ eq))).trans
      (conjunction small finite fn negative a x b y no).symm
  rcases split a x with rfl|ne
  · rcases split b y with rfl|ne
    · exact self a b
    exact forced (fun h => ne h.2)
  exact forced (fun h => ne h.1)

theorem unary_rule (negative : negativeEquality.{u}) (split : splitEq.{u})
    {α β : Type u} (c : α → β)
    (inj : ∀ a b, c a=c b → a=b)
    (self : ∀ a, (c a = c a) = (a=a))
    (a b : α) : (c a=c b) = (a=b) := by
  rcases split a b with rfl|ne
  · exact self a
  exact (negative (fun e => ne (inj a b e))).trans (negative ne).symm

open CompatibleCertificate
def certificate : Prop := ∀ t : Expr, (t=t) = (¬False)

theorem certificate_exact (small : raw15.{1}) (finite : raw24) (fn : raw23.{1,1})
    (negative : negativeEquality.{0}) (split : splitEq.{0})
    (pol : raw13) (allB : raw25.{0}) (empty : raw21.{0}) :
    raw10 ∧ raw11 ∧ raw12 ↔ certificate := by
  have mask (m : Mask) : (m=m) = (¬False) := by
    have bits (b : Bool) : (b=b) = (¬False) := by
      cases b with
      | false => exact boolean_zero negative pol
      | true => exact boolean_one negative small allB empty
    have ext : pointwise.{1,1} := logic23obstruction.mp (function_logical fn)
    have eq := @ext (Fin 3) (fun _ => Prop)
      (fun i => m i=m i) (fun _ => ¬False) (fun i => bits (m i))
    exact (@fn _ _ m m).trans ((congrArg (fun P : Fin 3 → Prop => ∀ i, P i) eq).trans
      (@small (¬False) (Fin 3) ⟨0⟩))
  constructor
  · rintro ⟨join,meet,atom⟩ t
    induction t with
    | select m => exact (atom m m).trans (mask m)
    | join a b h k => exact (join a b a b).trans ((congrArg₂ And h k).trans (duplicate small finite _))
    | meet a b h k => exact (meet a b a b).trans ((congrArg₂ And h k).trans (duplicate small finite _))
  intro cert
  exact ⟨binary_rule small finite fn negative split Expr.join (fun a b c d => (logic10 a b c d).mp)
      (fun a b => (cert _).trans ((congrArg₂ And (cert a) (cert b)).trans (duplicate small finite _)).symm),
    binary_rule small finite fn negative split Expr.meet (fun a b c d => (logic11 a b c d).mp)
      (fun a b => (cert _).trans ((congrArg₂ And (cert a) (cert b)).trans (duplicate small finite _)).symm),
    unary_rule negative split Expr.select (fun a b => (logic12 a b).mp)
      (fun m => (cert _).trans (mask m).symm)⟩

open ProjectiveArithmetic

/-- The right side contains only reflexive equations on the six
    projective atoms and conjunctions, in the order of the tree. -/
def leaves {k : Kind} (t : Construction k) : Prop :=
  Construction.rec (motive := fun _ _ => Prop) (fun a => a=a)
    (fun _ _ p q => p ∧ q) (fun _ _ p q => p ∧ q) t

def projective : Prop := ∀ {k : Kind} (t : Construction k), (t=t) = leaves t

theorem projective_exact (small : raw15.{1}) (finite : raw24) (fn : raw23.{1,1})
    (negative : negativeEquality.{0}) (split : splitEq.{0}) :
    raw32 ∧ raw33 ∧ raw34 ↔ projective := by
  constructor
  · rintro ⟨atom,join,meet⟩ k t
    induction t with
    | atom a => exact atom a a
    | join a b h v => exact (join a b a b).trans (congrArg₂ And h v)
    | meet a b h v => exact (meet a b a b).trans (congrArg₂ And h v)
  intro self
  exact ⟨unary_rule negative split Construction.atom (fun a b => (logic32 a b).mp)
      (fun a => self (.atom a)),
    binary_rule small finite fn negative split Construction.join (fun a b c d => (logic33 a b c d).mp)
      (fun a b => (self (.join a b)).trans (congrArg₂ And (self a) (self b)).symm),
    binary_rule small finite fn negative split Construction.meet (fun a b c d => (logic34 a b c d).mp)
      (fun a b => (self (.meet a b)).trans (congrArg₂ And (self a) (self b)).symm)⟩

theorem right_unit (fn : raw23.{1,1}) (small : raw15.{1}) (finite : raw24)
    (allB : raw25.{0}) (empty : raw21.{0}) (neg : negativeEquality.{0}) (P : Prop) :
    (P ∧ ¬False) = P := by
  have ext : pointwise.{1,1} := logic23obstruction.mp (function_logical fn)
  have empty_test : (∀ _ : Fin 0, P) = (true=true) := by
    have h := @allB (Fin 0) (fun _ => true) []
    refine Eq.trans ?_ h.symm
    apply congrArg (fun F : Fin 0 → Prop => ∀ i, F i)
    exact ext (fun i => False.elim (Nat.not_lt_zero _ i.isLt))
  have t := (@finite 0 (fun _ => P)).trans
    (congrArg (And P) (empty_test.trans (boolean_one neg small allB empty)))
  exact t.symm.trans (@small P (Fin 1) ⟨0⟩)

theorem empty_arrow (fn : raw23.{0,1}) (P : Prop) : (False → P) = (¬False) := by
  have ext : pointwise.{0,1} := logic23obstruction.mp (function_logical fn)
  apply congrArg (fun F : False → Prop => ∀ h, F h)
  exact ext (fun i => False.elim i)

/-- Select the last coordinate for extraction and discard its old
    occurrence. The other coordinates are quantified once each. -/
theorem last (cut : raw27.{1}) (arrow : raw15.{0}) (fn : raw23.{1,1}) (n : Nat)
    (i : Fin n) (P : Fin n → Prop) :
    (∀ j, P j) = (P i ∧ ∀ j, (j.val ≠ i.val) → P j) := by
  have ext : pointwise.{1,1} := logic23obstruction.mp (function_logical fn)
  refine Eq.trans ?_ (@cut (Fin n) P (fun j => j.val ≠ i.val) i)
  apply congrArg (fun F : Fin n → Prop => ∀ i, F i)
  apply ext
  intro j
  have cases : Nonempty (j=i ∨ j.val≠i.val) := by
    cases Nat.decEq j.val i.val with
    | isTrue e => exact ⟨.inl (Fin.ext e)⟩
    | isFalse e => exact ⟨.inr e⟩
  exact (@arrow (P j) _ cases).symm

theorem terminal (neg : negativeEquality.{0}) (fn : raw23.{0,1}) (n : Nat) (P : Prop) : ((n≠n) → P) = (¬False) := by
  have h : (n≠n) = False := neg_false neg fn _ (Eq.refl n)
  exact (congrArg (fun p => p → P) h).trans (empty_arrow fn P)

theorem final_value (fn : raw23.{1,1}) (small : raw15.{1}) (P : Fin 1 → Prop) :
    (∀ i, P i) = P 0 := by
  have ext : pointwise.{1,1} := logic23obstruction.mp (function_logical fn)
  refine Eq.trans ?_ (@small (P 0) (Fin 1) ⟨0⟩)
  apply congrArg (fun F : Fin 1 → Prop => ∀ i, F i)
  apply ext
  rintro ⟨n,h⟩
  cases n with
  | zero => rfl
  | succ n => exact (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ h)).elim

theorem commute (cut : raw27.{1}) (arrow : raw15.{0}) (small : raw15.{1})
    (finite : raw24) (fn : raw23.{1,1}) (emptyFn : raw23.{0,1})
    (neg : negativeEquality.{0}) (unit : ∀ P : Prop, (P ∧ ¬False) = P) (A B : Prop) :
    (A ∧ B) = (B ∧ A) := by
  let P : Fin 2 → Prop := fun i => Nat.rec A (fun _ _ => B) i.val
  have left := (@finite 1 P).trans (congrArg (And A) (@small B (Fin 1) ⟨0⟩))
  have right := (@finite 1 (fun j : Fin 2 => j.val ≠ 1 → P j)).trans (congrArg₂ And
    (@arrow A (0≠(1:Nat)) ⟨fun e => Nat.noConfusion e⟩)
    ((final_value fn small (fun j => j.succ.val ≠ 1 → B)).trans (terminal neg emptyFn 1 B)))
  exact left.symm.trans ((last cut arrow fn 2 1 P).trans (congrArg (And B) (right.trans (unit A))))

theorem associative (cut : raw27.{1}) (arrow : raw15.{0}) (small : raw15.{1})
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
  exact (commute cut arrow small finite fn emptyFn neg unit (A ∧ B) C).trans
    (((last cut arrow fn 3 2 P).trans (congrArg (And C) right)).symm.trans left)
/-- At an arbitrary natural number chosen as zero, keep the left
    argument unless the right argument is zero. This operation
    satisfies exactly the laws used by the product rule. -/
theorem or_duplicate (product : raw31.{0}) (j : Nat) : (j=j ∨ j=j) = (j=j) := by
  let op (a b : Nat) := match Nat.decEq b j with
    | isTrue _ => j
    | isFalse _ => a
  have zero (a : Nat) : op j a = j := by
    unfold op
    cases Nat.decEq a j <;> rfl
  letI m : MulZeroClass Nat := {
    zero := j
    mul := op
    zero_mul := zero
    mul_zero := by
      intro a
      change op a j = j
      unfold op
      cases Nat.decEq j j with
      | isTrue _ => rfl
      | isFalse ne => exact (ne rfl).elim }
  have nz : @NoZeroDivisors Nat m.toMul m.toZero := by
    refine @NoZeroDivisors.mk Nat m.toMul m.toZero ?_
    intro a b eq
    change op a b = j at eq
    unfold op at eq
    revert eq
    cases Nat.decEq b j with
    | isTrue hb => exact fun _ => .inr hb
    | isFalse _ => exact fun e => .inl e
  exact (@product Nat m nz j j).symm.trans (congrArg (fun a => a=j) (zero j))

theorem member_normal (neg : negativeEquality.{0}) (app : raw18.{0})
    (empty : raw21.{0}) (single : raw22.{0}) (product : raw31.{0})
    (j : Nat) (s : List Nat) : (j ∈ s) = False ∨ (j ∈ s) = (j=j) := by
  have right : ((j=j) ∨ False) = (j=j) :=
    (congrArg₂ Or (@single Nat j j).symm (@empty Nat j).symm).trans
      ((@app Nat j [j] []).symm.trans (@single Nat j j))
  induction s with
  | nil => exact .inl (@empty Nat j)
  | cons a s ih =>
    have step := @cons_rule app single Nat a s j
    cases Nat.decEq j a with
    | isTrue eq =>
      subst a
      right
      rcases ih with no|yes
      · exact step.trans ((congrArg (Or (j=j)) no).trans right)
      exact step.trans ((congrArg (Or (j=j)) yes).trans (or_duplicate product j))
    | isFalse ne =>
      have eq := step.trans ((congrArg (fun P => P ∨ j ∈ s) ((neg ne).trans (@empty Nat j).symm)).trans
        (@app Nat j [] s).symm)
      exact ih.imp (fun no => eq.trans no) (fun yes => eq.trans yes)

theorem remove_rule (neg : negativeEquality.{0}) (app : raw18.{0})
    (empty : raw21.{0}) (single : raw22.{0}) (product : raw31.{0})
    (small : raw15.{1}) (finite : raw24) (fn : raw23.{1,1}) (ar : raw23.{0,1})
    (unit : ∀ P : Prop, (¬False ∧ P) = P) : raw17 := by
  intro i j s
  have h := logic17 i j s
  have mem := member_normal neg app empty single product j
  have result := mem (ConstructiveScope.removeRegister i s)
  cases Nat.decEq j i with
  | isTrue eq =>
    subst i
    have out := result.resolve_right (fun e => (h.mp (Eq.mpr e rfl)).1 rfl)
    have no : (j≠j) = False := neg_false neg ar _ (Eq.refl j)
    apply out.trans
    apply Eq.symm
    rcases mem s with miss|hit
    · exact (congrArg₂ And no miss).trans (duplicate small finite _)
    have bad : (true=false) = False := neg (fun h => Bool.noConfusion h)
    exact (congrArg₂ And (no.trans bad.symm) hit).trans
      (conjunction small finite fn neg true false j j (fun h => Bool.noConfusion h.1))
  | isFalse ne =>
    have keep : (j≠i ∧ j ∈ s) = (j ∈ s) :=
      (congrArg (fun P => ¬P ∧ j ∈ s) (neg ne)).trans (unit _)
    apply Eq.trans _ keep.symm
    rcases result with out|out <;> rcases mem s with mem'|mem'
    · exact out.trans mem'.symm
    · exact (Eq.mp out (h.mpr ⟨ne,Eq.mpr mem' rfl⟩)).elim
    · exact (Eq.mp mem' (h.mp (Eq.mpr out rfl)).2).elim
    exact out.trans mem'.symm

/-- Four specializations of the retained polymorphic rules used
    by the two finite encodings and the extraction argument. -/
def extra : Prop := raw15.{0} ∧ raw23.{1,1} ∧ raw27.{1} ∧ raw31.{0}

def basis : Prop :=
  instances.{u} ∧ extra ∧
  raw01.{u} ∧ raw13 ∧ raw15.{u} ∧ raw18.{u} ∧ raw19 ∧
  raw21.{u} ∧ raw22.{u} ∧ raw23.{v,w} ∧ raw24 ∧ raw25.{u} ∧
  raw27.{u} ∧ raw31.{u} ∧ raw36.{u} ∧ certificate ∧ projective

theorem compress : historical.{u,v,w} ∧ extra ↔ basis.{u,v,w} := by
  apply Iff.trans (and_congr compression Iff.rfl)
  constructor
  · rintro ⟨⟨l,h01,h10,h11,h12,h13,h15,_,_,h18,h19,h21,h22,h23,h24,h25,h27,_,h31,
      h32,h33,h34,h36⟩,ex⟩
    obtain ⟨k,nh,_,empty,_,_,vec,allB⟩ := id l
    have d : splitEq.{0} := lower_split (exact_forces_split vec h36)
    have f : negativeEquality.{0} := two_exact.mp k
    exact ⟨l,ex,h01,h13,h15,h18,h19,h21,h22,h23,h24,h25,h27,h31,h36,
      (certificate_exact nh h24 ex.2.1 f d h13 allB empty).mp ⟨h10,h11,h12⟩,
      (projective_exact nh h24 ex.2.1 f d).mp ⟨h32,h33,h34⟩⟩
  rintro ⟨l,ex,h01,h13,h15,h18,h19,h21,h22,h23,h24,h25,h27,h31,h36,cert,tree⟩
  obtain ⟨k,nh,_,empty,_,ar,vec,allB⟩ := id l
  have d : splitEq.{0} := lower_split (exact_forces_split vec h36)
  have f : negativeEquality.{0} := two_exact.mp k
  obtain ⟨h10,h11,h12⟩ := (certificate_exact nh h24 ex.2.1 f d h13 allB empty).mpr cert
  obtain ⟨h32,h33,h34⟩ := (projective_exact nh h24 ex.2.1 f d).mpr tree
  have h16 : raw16.{u} := list_nil nh h24 vec (two_exact.mp h01)
  have unit := right_unit ex.2.1 nh h24 allB empty f
  have h28 : raw28 := associative ex.2.2.1 ex.1 nh h24 ex.2.1 ar f unit
  have h17 : raw17 := remove_rule f l.2.2.1 empty l.2.2.2.2.1 ex.2.2.2 nh h24 ex.2.1 ar
    (fun P => (commute ex.2.2.1 ex.1 nh h24 ex.2.1 ar f unit _ _).trans (unit P))
  exact ⟨⟨l,h01,h10,h11,h12,h13,h15,h16,h17,h18,h19,h21,h22,h23,h24,h25,h27,h28,h31,
    h32,h33,h34,h36⟩,ex⟩
end Concise.Tagged
