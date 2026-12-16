/- A table consists of a countable assignment and a row of three entries.
   A command writes one register and replaces the row. Its first entry
   is chosen by a bit. No equality test on the entry type is used. -/
set_option autoImplicit false
namespace Concise.Front.Calibration

variable {A : Type} {z u : A}

abbrev three : NeZero 3 := ⟨fun e => Nat.noConfusion e⟩
attribute [local instance 3000] three

def Table (A : Type) := (Nat → A) × (Fin 3 → A)
def Command (A : Type) := Bool × A × A × A

def write (f : Nat → A) (i : Nat) (y : A) (j : Nat) : A :=
  if h : j = i then Eq.ndrec (motive := fun _ : Nat => A) y h.symm else f j

/-- Local finite induction using a direct successor nonzero proof. -/
abbrev succNe (n : Nat) : NeZero (n+1) := ⟨fun e => Nat.noConfusion e⟩
attribute [local instance 3200] succNe
theorem zeroSlot {n : Nat} (h : 0 < n+1) : (⟨0,h⟩ : Fin (n+1)) = 0 := rfl

def prepend {n : Nat} {motive : Fin (n+1) → Sort _} (x : motive 0)
    (next : ∀ i : Fin n, motive i.castSucc → motive i.succ) :
    ∀ i : Fin (n+1), motive i
  | ⟨i,h⟩ => go i h
where
  go : ∀ (i : Nat) (h : i < n+1), motive ⟨i,h⟩
  | 0, _ => by rwa [zeroSlot]
  | i+1, h => next ⟨i,Nat.lt_of_succ_lt_succ h⟩ (go i (Nat.lt_of_succ_lt h))

def row (x y w : A) : Fin 3 → A :=
  prepend (motive := fun _ => A) x (fun i _ =>
    prepend (motive := fun _ => A) y (fun j _ =>
      prepend (motive := fun _ => A) w (fun k _ => Fin.elim0 k) j) i)

def tick (z u : A) (i : Nat) (s : Table A) (c : Command A) : Table A :=
  (write s.1 i c.2.1, row (cond c.1 u z) c.2.2.1 c.2.2.2)

def single {B : Type} (P : B → Prop) : Prop :=
  ∃ b, P b ∧ ∀ d, P d → d = b

/-- There is exactly one command that returns the entire normalized table. -/
def uniqueReturn (z u : A) : Prop :=
  ∀ (i : Nat) (s : Table A), s.2 0 = u →
    single (fun c => tick z u i s c = s)

def sameReadings (s t : Table A) : Prop :=
  (∀ i, s.1 i = t.1 i) ∧ (∀ j, s.2 j = t.2 j)

def uniqueReadings (z u : A) : Prop :=
  ∀ (i : Nat) (s : Table A), s.2 0 = u →
    single (fun c => sameReadings (tick z u i s c) s)

def record (i : Nat) (s : Table A) : Command A :=
  (true, s.1 i, s.2 1, s.2 2)

theorem written (f : Nat → A) (i : Nat) (y : A) : write f i y i = y := by
  unfold write
  rw [dif_pos rfl]

theorem unchanged (f : Nat → A) (i j : Nat) : write f i (f i) j = f j := by
  unfold write
  by_cases e : j = i
  · subst j
    exact written f i _
  · rw [dif_neg e]

theorem coordinates {x : Fin 3 → A} (a : x 0 = u) (i : Fin 3) :
    row u (x 1) (x 2) i = x i := by
  obtain ⟨n,p⟩ := i
  cases n
  · exact a.symm
  rename_i n
  cases n
  · rfl
  rename_i n
  cases n
  · rfl
  rename_i n
  exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 3 n) p)

theorem observed (z : A) (i : Nat) {s : Table A} (a : s.2 0 = u) :
    sameReadings (tick z u i s (record i s)) s :=
  ⟨unchanged s.1 i, coordinates a⟩

theorem exactReads {s t : Table A} (h : s = t) : sameReadings s t := by
  cases h
  exact ⟨fun _ => rfl,fun _ => rfl⟩

theorem pairEq {B : Type} {x y : A} {v w : B} (e : x = y) (f : v = w) :
    (x,v) = (y,w) := by cases e; cases f; rfl

theorem recovered (h : u ≠ z) {i : Nat} {s : Table A} (a : s.2 0 = u)
    {c : Command A} (p : sameReadings (tick z u i s c) s) : c = record i s := by
  have e : c.2.1 = s.1 i := (written s.1 i c.2.1).symm.trans (p.1 i)
  have b : c.1 = true := by
    have d : cond c.1 u z = u := (p.2 0).trans a
    cases e : c.1 with
    | false =>
      rw [e] at d
      exact False.elim (h d.symm)
    | true => rfl
  have t : c.2.2.1 = s.2 1 := p.2 1
  have w : c.2.2.2 = s.2 2 := p.2 2
  exact pairEq b (pairEq e (pairEq t w))

/-- Changing the control bit makes a second, distinct command with
    exactly the same output when the marks agree. -/
theorem distinct {i : Nat} (s : Table A)
    (h : single (fun c => tick z u i s c = s)) : u ≠ z := by
  intro e
  subst u
  obtain ⟨⟨b,d⟩,p,q⟩ := h
  have eq : tick z z i s (!b,d) = tick z z i s (b,d) := by cases b <;> rfl
  have f : (!b) = b := congrArg Prod.fst (q _ (eq.trans p))
  cases b <;> cases f

theorem readingsCriterion : uniqueReadings z u ↔ u ≠ z := by
  constructor
  · intro h e
    subst u
    let s : Table A := (fun _ => z,fun _ => z)
    obtain ⟨c,_,q⟩ := h 0 s rfl
    have t : record 0 s = c := q _ (observed z 0 rfl)
    have f : (false,z,z,z) = c := q _ (observed z 0 (s:=s) rfl)
    exact Bool.noConfusion (show false = true from congrArg Prod.fst (f.trans t.symm))
  · exact fun h i s a => ⟨record i s,observed z i a,fun _ p => recovered h a p⟩

theorem preciseRecord {i : Nat} {s : Table A} (a : s.2 0 = u) :
    single (fun c => tick z u i s c = s) ↔
    u ≠ z ∧ tick z u i s (record i s) = s := by
  constructor
  · intro h
    have sep := distinct s h
    obtain ⟨c,p,_⟩ := h
    have e := recovered sep a (exactReads p)
    exact ⟨sep,e ▸ p⟩
  · exact fun h => ⟨_,h.2,fun _ p => recovered h.1 a (exactReads p)⟩

theorem returnCriterion : uniqueReturn z u ↔
    (∀ f : Nat → A, ∀ i, write f i (f i) = f) ∧ u ≠ z ∧
    (∀ x : Fin 3 → A, x 0 = u → row u (x 1) (x 2) = x) := by
  constructor
  · intro h
    have k (i : Nat) (s : Table A) (a : s.2 0 = u) :=
      (preciseRecord a).mp (h i s a)
    exact ⟨fun f i => congrArg Prod.fst (k i (f,fun _ => u) rfl).2,
      (k 0 (fun _ => u,fun _ => u) rfl).1,
      fun x a => congrArg Prod.snd (k 0 (fun _ => u,x) a).2⟩
  · intro h i s a
    exact (preciseRecord a).mpr ⟨h.2.1,pairEq (h.1 s.1 i) (h.2.2 s.2 a)⟩


/-- Existence here allows either control bit and any three scalar entries. -/
def attainable (z u : A) : Prop :=
  ∀ (i : Nat) (s : Table A), s.2 0 = u → ∃ c, tick z u i s c = s

def reflection (z u : A) : Prop :=
  ∀ (i : Nat) (s : Table A), s.2 0 = u →
    ∀ c, sameReadings (tick z u i s c) s → tick z u i s c = s

/-- On the image of the write operation, coordinate agreement suffices
    for equality of whole tables. The two tags may coincide in the carrier. -/
theorem imageEquality {i : Nat} {s : Table A} {c d : Command A}
    (p : sameReadings (tick z u i s c) (tick z u i s d)) :
    tick z u i s c = tick z u i s d := by
  have reg := (written s.1 i c.2.1).symm.trans ((p.1 i).trans (written s.1 i d.2.1))
  have b : cond c.1 u z = cond d.1 u z := p.2 0
  have t : c.2.2.1 = d.2.2.1 := p.2 1
  have w : c.2.2.2 = d.2.2.2 := p.2 2
  unfold tick
  rw [reg,b,t,w]

theorem reflectIff : reflection z u ↔ attainable z u := by
  constructor
  · exact fun h i s a => ⟨_,h i s a _ (observed z i a)⟩
  · intro h i s a c p
    obtain ⟨d,e⟩ := h i s a
    exact (imageEquality (show sameReadings (tick z u i s c) (tick z u i s d) from
      Eq.mpr (congrArg (sameReadings (tick z u i s c)) e) p)).trans e

theorem existenceCriterion : attainable z u ↔
    (∀ f : Nat → A, ∀ i, write f i (f i) = f) ∧
    (∀ x : Fin 3 → A, x 0 = u → row u (x 1) (x 2) = x) := by
  constructor
  · intro h
    have k (i : Nat) (s : Table A) (a : s.2 0 = u) :=
      reflectIff.mpr h i s a _ (observed z i a)
    exact ⟨fun f i => congrArg Prod.fst (k i (f,fun _ => u) rfl),
      fun x a => congrArg Prod.snd (k 0 (fun _ => u,x) a)⟩
  · exact fun h i s a => ⟨record i s,pairEq (h.1 s.1 i) (h.2 s.2 a)⟩

/-- A single table at register zero tests uniqueness. -/
def oneTest (z u : A) : Prop :=
  let s : Table A := (fun _ => z,fun _ => u)
  single (fun c => sameReadings (tick z u 0 s c) s)

theorem oneTestIff : oneTest z u ↔ uniqueReadings z u := by
  constructor
  · intro h
    apply readingsCriterion.mpr
    intro e
    subst u
    let s : Table A := (fun _ => z,fun _ => z)
    obtain ⟨c,_,q⟩ := h
    have t : record 0 s = c := q _ (observed z 0 (s:=s) rfl)
    have f : (false,z,z,z) = c := q _ (observed z 0 (s:=s) rfl)
    exact Bool.noConfusion (show false = true from congrArg Prod.fst (f.trans t.symm))
  · exact fun h => h 0 _ rfl

theorem splitReturn : uniqueReturn z u ↔ oneTest z u ∧ reflection z u := by
  constructor
  · intro h
    exact ⟨oneTestIff.mpr (readingsCriterion.mpr (returnCriterion.mp h).2.1),
      reflectIff.mpr (fun i s a => ⟨_,(preciseRecord a |>.mp (h i s a)).2⟩)⟩
  · intro h i s a
    obtain ⟨c,p,q⟩ := oneTestIff.mp h.1 i s a
    exact ⟨c,h.2 i s a c p,fun d e => q d (exactReads e)⟩

end Concise.Front.Calibration
