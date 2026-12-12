import NativeRelationSolution

/-! A finite implication calculus. A proof lists indices into the rule
table. Every premise must already have been established. A separate
test can certify that every enabled rule has fired. -/
set_option genInjectivity false
set_option maxHeartbeats 1400000
namespace Concise.NativeClosureProof

abbrev Rule := List Nat × Nat
abbrev Table := List Rule
abbrev Question := List Nat × List Nat
abbrev Proof := List Nat
abbrev Interpretation := Nat → Prop

def Holds (V : Interpretation) (xs : List Nat) : Prop := ∀ i, i ∈ xs → V i
def Valid (V : Interpretation) (r : Rule) : Prop := Holds V r.1 → V r.2
def Models (V : Interpretation) (T : Table) : Prop := ∀ r, r ∈ T → Valid V r
def Entails (T : Table) (q : Question) : Prop :=
  ∀ V, Models V T → Holds V q.1 → Holds V q.2

def includes (xs ys : List Nat) : Bool := ys.all (fun i => decide (i ∈ xs))

theorem includes_iff (xs ys : List Nat) : includes xs ys=true ↔ ∀ i, i ∈ ys → i ∈ xs := by
  simp [includes]

theorem restrict {V : Interpretation} {xs ys : List Nat} (h : Holds V xs)
    (e : includes xs ys=true) : Holds V ys :=
  fun i hi => h i ((includes_iff xs ys).mp e i hi)

def run (T : Table) : List Nat → Proof → Option (List Nat)
  | xs, [] => some xs
  | xs, i::is => do
      let r ← T[i]?
      if includes xs r.1 then run T (r.2::xs) is else none

def check (T : Table) (q : Question) (p : Proof) : Bool :=
  match run T q.1 p with
  | none => false
  | some xs => includes xs q.2

def closed (T : Table) (xs : List Nat) : Bool :=
  T.all fun r => !(includes xs r.1) || decide (r.2 ∈ xs)

theorem run_sound {V : Interpretation} {T : Table} (hv : Models V T)
    {xs ys : List Nat} {p : Proof} (hx : Holds V xs) (h : run T xs p=some ys) : Holds V ys := by
  induction p generalizing xs with
  | nil =>
    have he : xs=ys := Option.some.inj h
    exact he ▸ hx
  | cons i is ih =>
    cases he : T[i]? with
    | none => simp [run,he] at h
    | some r =>
      by_cases ha : includes xs r.1=true
      · have hm : r ∈ T := List.mem_of_getElem? he
        have hy := hv r hm (restrict hx ha)
        have hx' : Holds V (r.2::xs) := by
          intro j hj
          rcases List.mem_cons.mp hj with rfl|hj
          · exact hy
          · exact hx j hj
        exact ih hx' (by simpa [run,he,ha] using h)
      · simp [run,he,ha] at h

theorem sound {T : Table} {q : Question} {p : Proof} (h : check T q p=true) : Entails T q := by
  intro V hv hx
  unfold check at h
  cases he : run T q.1 p with
  | none => simp [he] at h
  | some ys =>
    rw [he] at h
    exact restrict (run_sound hv hx he) h

def mem (xs : List Nat) : Interpretation := fun i => i ∈ xs

theorem closed_iff (T : Table) (xs : List Nat) : closed T xs=true ↔ Models (mem xs) T := by
  constructor
  · intro h r hr ha
    have he := List.all_eq_true.mp h r hr
    have hm : includes xs r.1=true := (includes_iff _ _).mpr ha
    simp [hm] at he
    exact he
  · intro hv
    apply List.all_eq_true.mpr
    intro r hr
    by_cases h : includes xs r.1=true
    · have hm : r.2 ∈ xs := hv _ hr ((includes_iff _ _).mp h)
      simp [hm]
    · simp [h]

def complete (T : Table) (q : Question) (p : Proof) : Bool :=
  check T q p && includes q.2 q.1 && closed T q.2

/-- A positive completeness check exhibits the least closed extension
of the starting facts, up to membership and independent of order. -/
theorem least {T : Table} {q : Question} {p : Proof} (h : complete T q p=true) (i : Nat) :
    i ∈ q.2 ↔ ∀ V, Models V T → Holds V q.1 → V i := by
  obtain ⟨h₁,hc⟩ := Bool.and_eq_true _ _ |>.mp h
  obtain ⟨ha,hb⟩ := Bool.and_eq_true _ _ |>.mp h₁
  exact ⟨fun hi V hv hx => sound ha V hv hx i hi,
    fun hh => hh (mem q.2) ((closed_iff _ _).mp hc) ((includes_iff _ _).mp hb)⟩

theorem fixed {T : Table} {q : Question} {p : Proof} (h : complete T q p=true)
    (r : Rule) (hr : r ∈ T) : (∀ i, i ∈ r.1 → i ∈ q.2) → r.2 ∈ q.2 :=
  ((closed_iff T q.2).mp ((Bool.and_eq_true _ _).mp h).2) r hr

/-- A closed countermodel rules out every derivation of a missing conclusion. -/
theorem impossible {T : Table} {q : Question} {xs : List Nat} (hc : closed T xs=true)
    (hi : includes xs q.1=true) (ho : includes xs q.2=false) (p : Proof) : check T q p=false := by
  cases he : check T q p with
  | false => rfl
  | true =>
    have hx := sound he (mem xs) ((closed_iff _ _).mp hc) ((includes_iff _ _).mp hi)
    exact Bool.noConfusion (ho.symm.trans ((includes_iff _ _).mpr hx))

end Concise.NativeClosureProof
