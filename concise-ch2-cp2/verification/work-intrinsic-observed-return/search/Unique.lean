set_option autoImplicit false
set_option linter.unusedVariables false
set_option genInjectivity false
set_option maxHeartbeats 20000000
set_option maxRecDepth 20000
namespace Concise.ConstructiveScope
open Drk.Logicality.NativeArithmetic Drk.Logicality.NativeEquations
open ConstructiveTreeChecker ConstructiveTraceChecker ConstructiveSoundness

/-- The original order of all binders is preserved. These definitions only
    name the open statements. The replay checks them against the archive. -/
def scOne_derivation : Prop :=
  ∀ (φ : NFormula) (hs : Supported φ) (hclosed : formulaRegisters φ = [])
    (ρ : Nat → Nat) (htrue : numberFormula ρ φ),
    ∃ p : TraceProof, ConstructiveTraceChecker.infer p = some φ

def scOne_complete : Prop :=
  ∀ (φ : NFormula) (hclosed : formulaClosed φ = true) (hsupported : traceSupported φ = true)
    (ρ : Nat → Nat) (htrue : numberFormula ρ φ),
    ∃ p : TraceProof, ConstructiveTraceChecker.infer p = some φ

theorem scOne_agree : scOne_derivation ↔ scOne_complete :=
  ⟨fun d φ hc hs => d φ ((scClean_checked _).mp hs) ((scClean_closed _).mp hc),
   fun c φ hs hc => c φ ((scClean_closed _).mpr hc) ((scClean_checked _).mpr hs)⟩

theorem scOne_search : scOne_complete ↔ scFin_search (fun _ => 0) := by
  let ρ : Nat → Nat := fun _ => 0
  constructor
  · exact fun c => (scFin_exact_complete ρ).mp (fun φ hc hs => c φ hc hs ρ)
  intro h φ hc hs σ
  exact (scClean_search_iff σ).mpr
    ((scClean_search_iff ρ).mp ((scFin_exact_complete ρ).mpr h)) φ hc hs

theorem scOne_append {i : Nat} {xs ys : List Nat} (h : i ∈ xs ++ ys) :
    i ∈ xs ∨ i ∈ ys := by
  induction xs with
  | nil => exact .inr h
  | cons j xs ih =>
    rcases (mem_cons_iff _ j (xs ++ ys)).mp h with e|m
    · exact .inl ((mem_cons_iff _ _ _).mpr (.inl e))
    exact Or.imp (fun a => List.Mem.tail _ a) id (ih m)

def scOne_subset (xs ys : List Nat) : Prop := ∀ i, i ∈ xs → i ∈ ys

theorem scOne_join {a b c d : List Nat} (ac : scOne_subset a c) (bd : scOne_subset b d) :
    scOne_subset (a ++ b) (c ++ d) := by
  intro i h
  exact (scOne_append h).elim (fun t => List.mem_append_left _ (ac i t))
    (fun t => List.mem_append_right _ (bd i t))

theorem scOne_bind {a b : List Nat} (j : Nat) (sub : scOne_subset a b) :
    scOne_subset (removeRegister j a) (removeRegister j b) := by
  intro i h
  obtain ⟨ne,m⟩ := (mem_removeRegister j i a).mp h
  exact (mem_removeRegister j i b).mpr ⟨ne,sub i m⟩

theorem scOne_cases {φ : NFormula} (h : scFin_Row φ) (ρ : Nat → Nat) :
    numberFormula ρ φ ∨ ¬ numberFormula ρ φ := by
  cases e : scFin_eval ρ φ with
  | true => exact .inl ((scFin_eval_iff h ρ).mp e)
  | false => exact .inr fun v => Bool.noConfusion (e.symm.trans ((scFin_eval_iff h ρ).mpr v))

/-- Bounded formulas have bounded complements. No new free registers
    appear, even for nested alternating guards with dependent bounds. -/
theorem scOne_dual {φ : NFormula} (h : scFin_Row φ) :
    ∃ ψ, scFin_Row ψ ∧ scOne_subset (formulaRegisters ψ) (formulaRegisters φ) ∧
      ∀ ρ, numberFormula ρ ψ ↔ ¬ numberFormula ρ φ := by
  induction h with
  | equal a b => exact ⟨_,.notEqual a b,fun _ => id,fun _ => Iff.rfl⟩
  | notEqual a b =>
    refine ⟨_,.equal a b,fun _ => id,fun ρ => ⟨fun p d => d p,?_⟩⟩
    exact scFin_decided (scFin_eval_iff (.equal a b) ρ)
  | notLess k a b ha hb =>
    have ka : k ∉ termRegisters (.plus a (.lit 1)) :=
      fun h => (scOne_append (xs := termRegisters a) (ys := []) h).elim ha List.not_mem_nil
    refine ⟨_,.notLess k b (.plus a (.lit 1)) hb ka,?_,?_⟩
    · change scOne_subset (formulaRegisters (lessAt k b (.plus a (.lit 1))))
        (formulaRegisters (lessAt k a b))
      rw [scClean_lessRegs hb ka,scClean_lessRegs ha hb]
      intro i m
      rcases scOne_append m with z|z
      · exact List.mem_append_right _ z
      exact (scOne_append (xs := termRegisters a) (ys := []) z).elim
        (fun v => List.mem_append_left _ v) (fun m => (List.not_mem_nil m).elim)
    intro ρ
    apply Iff.trans (scFin_guard ρ k _ _ hb ka)
    exact ⟨fun lt t => Nat.not_le_of_lt lt ((scFin_guard ρ k a b ha hb).mp t),
      fun d => Nat.lt_of_not_ge fun le => d ((scFin_guard ρ k a b ha hb).mpr le)⟩
  | @conj a b ha hb ih ig =>
    obtain ⟨u,hu,su,eu⟩ := ih
    obtain ⟨v,hv,sv,ev⟩ := ig
    refine ⟨_,.disj hu hv,scOne_join su sv,fun ρ => ⟨?_,?_⟩⟩
    · exact fun p t => Or.elim p (fun x => (eu ρ).mp x t.1) (fun y => (ev ρ).mp y t.2)
    intro no
    exact (scOne_cases ha ρ).elim (fun t => .inr ((ev ρ).mpr fun z => no ⟨t,z⟩))
      (fun f => .inl ((eu ρ).mpr f))
  | disj _ _ ih ig =>
    obtain ⟨u,hu,su,eu⟩ := ih
    obtain ⟨v,hv,sv,ev⟩ := ig
    exact ⟨_,.conj hu hv,scOne_join su sv,fun ρ =>
      ⟨fun p t => Or.elim t ((eu ρ).mp p.1) ((ev ρ).mp p.2),
       fun no => ⟨(eu ρ).mpr (fun x => no (.inl x)),(ev ρ).mpr (fun x => no (.inr x))⟩⟩⟩
  | @guarded i k b a ne hi hk ha ih =>
    obtain ⟨u,hu,su,eu⟩ := ih
    refine ⟨_,.bounded i k b ne hi hk hu,scOne_bind i
      (scOne_join (a := formulaRegisters (lessAt k b (.ref i))) (fun _ => id) su),?_⟩
    refine fun ρ => ⟨?_,?_⟩
    · rintro t ⟨n,g,x⟩
      exact t ⟨n,g,fun y => (eu _).mp y x⟩
    rintro no ⟨n,g,d⟩
    exact d ((eu _).mpr fun x => no ⟨n,g,x⟩)
  | @bounded i k b a ne hi hk ha ih =>
    obtain ⟨u,hu,su,eu⟩ := ih
    refine ⟨_,.guarded i k b ne hi hk hu,scOne_bind i
      (scOne_join (a := formulaRegisters (lessAt k b (.ref i))) (fun _ => id) su),?_⟩
    refine fun ρ => ⟨?_,?_⟩
    · rintro ⟨n,g,y⟩ t
      exact t ⟨n,g,(eu _).mp y⟩
    intro no
    apply scFin_decided (scFin_eval_iff (.guarded i k b ne hi hk hu) ρ)
    rintro fail
    apply no
    rintro ⟨n,g,d⟩
    exact fail ⟨n,g,(eu _).mpr d⟩

def scOne_hit (i : Nat) (ψ : NFormula) (n : Nat) : Prop :=
  numberFormula (Function.update (fun _ => 0) i n) ψ

def scOne_first (P : Nat → Prop) (n : Nat) : Prop :=
  P n ∧ ∀ m, m < n → ¬ P m

theorem scOne_only {P : Nat → Prop} {n m : Nat} (a : scOne_first P n) (b : scOne_first P m) :
    n = m := by
  rcases Nat.lt_trichotomy n m with lt|e|gt
  · exact (b.2 n lt a.1).elim
  · exact e
  exact (a.2 m gt b.1).elim

theorem scOne_single {i : Nat} {φ : NFormula} (hc : formulaRegisters (.existsReg i φ) = [])
    {k : Nat} (ki : k ≠ i) : k ∉ formulaRegisters φ := by
  intro m
  have f : k ∈ formulaRegisters (.existsReg i φ) := (mem_removeRegister i k _).mpr ⟨ki,m⟩
  rw [hc] at f
  exact List.not_mem_nil f

/-- Arbitrary values in a fresh register do not affect this row. -/
theorem scOne_ignore {i k : Nat} {φ : NFormula} (hc : formulaRegisters (.existsReg i φ) = [])
    (ki : k ≠ i) (n m : Nat) :
    numberFormula (Function.update (Function.update (fun _ => 0) k n) i m) φ ↔ scOne_hit i φ m := by
  let ρ : Nat → Nat := fun _ => 0
  apply Iff.trans (formula_substitution _ i m _).symm
  apply Iff.trans (formula_substitution ρ k n _).symm
  have e : k ∉ formulaRegisters (substituteNFormula i m φ) := by
    rw [formulaRegisters_substitute_clean]
    exact fun v => scOne_single hc ki ((mem_removeRegister _ _ _).mp v).2
  rw [scClean_fresh k n _ e]
  exact formula_substitution ρ i m _

/-- Compile first success into the bounded language itself. At the inclusive
    last index the row must hold, and at every earlier index its dual must hold. -/
theorem scOne_sparse {j : Nat} {φ : NFormula} (h : scFin_Row φ)
    (hc : formulaRegisters (.existsReg j φ) = []) :
    ∃ ψ, scFin_Row ψ ∧ formulaRegisters (.existsReg j.succ ψ) = [] ∧
      ∀ n, scOne_hit j.succ ψ n ↔ scOne_first (scOne_hit j φ) n := by
  obtain ⟨v,hv,sv,ev⟩ := scOne_dual h
  have vc : removeRegister j (formulaRegisters v) = [] := by
    apply (scClean_closed (.existsReg j v)).mp
    apply (formulaClosed_iff _).mpr
    intro i m
    obtain ⟨ne,a⟩ := (mem_removeRegister _ _ _).mp m
    exact scOne_single hc ne (sv i a)
  let i := j.succ
  let k := i.succ
  have ij : i ≠ j := Nat.succ_ne_self _
  have ji := Ne.symm ij
  have ki : k ≠ i := Nat.succ_ne_self _
  have kj : k ≠ j := Ne.symm (Nat.ne_of_lt (Nat.lt_trans (Nat.lt_succ_self j) (Nat.lt_succ_self i)))
  let e := NFormula.equal (.ref j) (.ref i)
  let row := NFormula.conj (.disj (.neg e) φ) (.disj e v)
  have fin : scFin_Row row := .conj (.disj (.notEqual _ _) h) (.disj (.equal _ _) hv)
  refine ⟨_,.bounded j k (.ref i) kj (scFin_ref ji) (scFin_ref ki) fin,?_,?_⟩
  · change removeRegister i (formulaRegisters (boundedAt j k (.ref i) row)) = []
    rw [scClean_boundRegs row kj (scFin_ref ji) (scFin_ref ki)]
    change removeRegister i ([i] ++ removeRegister j (([j,i] ++ formulaRegisters φ) ++
      ([j,i] ++ formulaRegisters v))) = []
    change removeRegister j (formulaRegisters φ) = [] at hc
    rw [remove_append_clean j,remove_append_clean j,remove_append_clean j,hc,vc,scClean_drop,
      scClean_take _ ij]
    change removeRegister i [i,i,i] = []
    rw [scClean_drop,scClean_drop,scClean_drop]
    rfl
  intro n
  let ρ := Function.update (fun _ => 0) i n
  let σ := fun m : Nat => Function.update ρ j m
  have val : evalNumber ρ (.ref i) = n := by
    change Function.update (fun _ : Nat => (0:Nat)) i n i = n
    exact Function.update_self i n (fun _ : Nat => (0:Nat))
  have eq (m : Nat) : numberFormula (σ m) e ↔ m = n := by
    change Function.update ρ j m j = Function.update ρ j m i ↔ _
    rw [Function.update_self,Function.update_of_ne ij]
    exact Iff.of_eq (congrArg (fun x => m=x) val)
  apply Iff.trans (scFin_bound ρ j k (.ref i) row kj (scFin_ref ji) (scFin_ref ki))
  rw [val]
  constructor
  · intro tests
    have holds (m : Nat) (le : m ≤ n) := scFin_decided (scFin_eval_iff fin (σ m)) (tests m le)
    refine ⟨(scOne_ignore hc ij n n).mp (Or.resolve_left (holds n Nat.le.refl).1
      (fun neg => neg ((eq n).mpr rfl))),?_⟩
    intro m lt t
    have dual : numberFormula (σ m) v := Or.resolve_left (holds m (Nat.le_of_lt lt)).2
      (fun z => Nat.ne_of_lt lt ((eq m).mp z))
    exact (ev _).mp dual ((scOne_ignore hc ij n m).mpr t)
  rintro ⟨hit,nothing⟩ m le d
  apply d
  rcases Nat.eq_or_lt_of_le le with rfl|lt
  · exact ⟨.inr ((scOne_ignore hc ij _ _).mpr hit),.inl ((eq _).mpr rfl)⟩
  exact ⟨.inl fun z => Nat.ne_of_lt lt ((eq m).mp z),
    .inr ((ev _).mpr fun z => nothing m lt ((scOne_ignore hc ij _ _).mp z))⟩

/-- A failed test advances to the next index. -/
def scOne_next (b : Nat → Bool) (m n : Nat) : Prop := m = n.succ ∧ b n = false

theorem scOne_access (b : Nat → Bool) (h : ∃ n, b n = true) : Acc (scOne_next b) 0 := by
  have endAt : ∀ d k, b (k+d) = true → Acc (scOne_next b) k := by
    intro d
    induction d with
    | zero =>
      intro k hit
      exact .intro _ fun _ e => (Bool.noConfusion (e.2.symm.trans hit))
    | succ d ih =>
      intro k hit
      refine .intro _ ?_
      rintro m ⟨rfl,_⟩
      apply ih
      rw [Nat.succ_add]
      exact hit
  obtain ⟨n,yes⟩ := h
  exact endAt n 0 (by rw [Nat.zero_add]; exact yes)


def scOne_scan (b : Nat → Bool) (k : Nat) (ok : Acc (scOne_next b) k) :
    {n : Nat // k ≤ n ∧ b n = true ∧ ∀ j, k ≤ j → j < n → b j ≠ true} :=
  by
    cases e : b k with
    | true =>
      exact ⟨k,Nat.le.refl,e,fun _ le lt => (Nat.not_lt_of_ge le lt).elim⟩
    | false =>
      obtain ⟨m,le,hit,min⟩ := scOne_scan b k.succ (ok.inv (show scOne_next b k.succ k from ⟨rfl,e⟩))
      refine ⟨m,Nat.le_of_succ_le le,hit,?_⟩
      intro j ij lt
      rcases Nat.eq_or_lt_of_le ij with rfl|gt
      · exact fun yes => Bool.noConfusion (e.symm.trans yes)
      exact min j gt lt
termination_by (⟨k,ok⟩ : {n // Acc (scOne_next b) n})
decreasing_by exact (show scOne_next b k.succ k from ⟨rfl,e⟩)

/-- Extract an actual number from a positive existence proof. Only an
    accessibility proof is eliminated to data. There is no choice function. -/
def scOne_least (b : Nat → Bool) (h : ∃ n, b n = true) :
    {n : Nat // scOne_first (fun k => b k = true) n} :=
  let sol := scOne_scan b 0 (scOne_access b h)
  ⟨sol.val,sol.property.2.1,fun j => sol.property.2.2 j (Nat.zero_le _)⟩

def scOne_unique (P : Nat → Prop) : Prop := ∀ x y, P x → P y → x = y

/-- Restricted stability of nonempty subsingletons. Each predicate is
    tested by a closed bounded formula with one free register. -/
def scOne_law : Prop :=
  ∀ i φ, scFin_Row φ → formulaRegisters (.existsReg i φ) = [] →
    scOne_unique (scOne_hit i φ) →
    (¬ ∀ n, ¬ scOne_hit i φ n) → ∃ n, scOne_hit i φ n

theorem scOne_exact : scOne_complete ↔ scOne_law := by
  apply Iff.trans scOne_search
  constructor
  · intro search i φ h c _ no
    obtain ⟨n,t⟩ := search i φ h c (fun d => no fun k hit =>
      d ⟨k,(scFin_eval_iff h _).mpr hit⟩)
    exact ⟨n,(scFin_eval_iff h _).mp t⟩
  intro law j φ h c nn
  obtain ⟨ψ,fin,closed,eq⟩ := scOne_sparse h c
  have uniq : scOne_unique (scOne_hit j.succ ψ) :=
    fun x y u v => scOne_only ((eq x).mp u) ((eq y).mp v)
  let b := fun n : Nat => scFin_eval (Function.update (fun _ => 0) j n) φ
  have no : ¬ ∀ n, ¬ scOne_hit j.succ ψ n := by
    intro never
    apply nn
    intro witness
    obtain ⟨n,yes,min⟩ := scOne_least b witness
    exact never n ((eq n).mpr ⟨(scFin_eval_iff h _).mp yes,
      fun m lt hit => min m lt ((scFin_eval_iff h _).mpr hit)⟩)
  obtain ⟨n,t⟩ := law j.succ ψ fin closed uniq no
  exact ⟨n,(scFin_eval_iff h _).mpr ((eq n).mp t).1⟩

theorem scOne_derivation_exact : scOne_derivation ↔ scOne_law := scOne_agree.trans scOne_exact

def scOne_bit (φ : NFormula) (n : Nat) :=
  ConstructiveCodecs.checkTraceProofCode n (encodeNFormula φ)

/-- Actual data include the least accepted integer and its decoded proof.
    Minimality ranges over all smaller integers, including malformed codes. -/
def scOne_output (φ : NFormula) : Type :=
  {r : Nat × TraceProof // scOne_first (fun n => scOne_bit φ n = true) r.1 ∧
    ConstructiveCodecs.decodeTraceProof r.1 = some r.2 ∧ infer r.2 = some φ}

def scOne_decode (φ : NFormula) (n : Nat) (yes : scOne_bit φ n = true) :
    {p : TraceProof // ConstructiveCodecs.decodeTraceProof n = some p ∧ infer p = some φ} := by
  unfold scOne_bit ConstructiveCodecs.checkTraceProofCode at yes
  rw [ConstructiveRoundtrip.decodeNFormula_encode] at yes
  cases d : ConstructiveCodecs.decodeTraceProof n with
  | none =>
    rw [d] at yes
    exact Bool.noConfusion yes
  | some p =>
    rw [d] at yes
    exact ⟨p,rfl,(accepted_iff_infer p φ).mp yes⟩

def scOne_run (φ : NFormula) (h : ∃ p : TraceProof, infer p = some φ) :
    scOne_output φ := by
  let least := scOne_least (scOne_bit φ) ((scClean_code φ).mp h)
  let p := scOne_decode φ least.val least.property.1
  exact ⟨(least.val,p.val),least.property,p.property⟩

theorem scOne_canonical (φ : NFormula) (x y : scOne_output φ) : x = y := by
  obtain ⟨⟨n,p⟩,a,h,_⟩ := x
  obtain ⟨⟨m,q⟩,b,g,_⟩ := y
  have eq : n = m := scOne_only a b
  subst m
  have same : p = q := Option.some.inj (h.symm.trans g)
  subst q
  rfl

/-- A guarded row already admits the canonical producer unconditionally,
    given a proof of the original truth hypothesis. -/
def scOne_guarded (φ : NFormula) (hc : formulaClosed φ = true) (hw : scFin_Wide φ)
    (ρ : Nat → Nat) (ht : numberFormula ρ φ) : scOne_output φ :=
  scOne_run φ (scFin_complete ρ φ hc hw ht)

def scOne_selector : Type :=
  ∀ (φ : NFormula), formulaClosed φ = true → traceSupported φ = true →
    ∀ (ρ : Nat → Nat), numberFormula ρ φ → scOne_output φ

def scOne_produce (h : scOne_complete) : scOne_selector :=
  fun φ hc hs ρ t => scOne_run φ (h φ hc hs ρ t)

theorem scOne_data : Nonempty scOne_selector ↔ scOne_law := by
  apply Iff.trans _ scOne_exact
  constructor
  · rintro ⟨f⟩ φ hc hs ρ t
    exact ⟨_,(f φ hc hs ρ t).property.2.2⟩
  exact fun h => ⟨scOne_produce h⟩

/-- Before the first success, swap the false and true copies of each
    number. From the first success on, pair the true copy with the next
    false copy. A first success leaves just one unpaired point. -/
def scOne_turn (b : Nat → Bool) : Nat × Bool → Nat × Bool
  | (n,true) => if scFin_any n b = true then (n.succ,false) else (n,false)
  | (0,false) => if scFin_any 0 b = true then (0,false) else (0,true)
  | (n+1,false) =>
    if scFin_any n b = true then (n,true)
    else if scFin_any n.succ b = true then (n.succ,false) else (n.succ,true)

theorem scOne_down {b : Nat → Bool} {n : Nat} (q : ¬scFin_any n.succ b = true) :
    ¬scFin_any n b = true := by
  intro y
  obtain ⟨k,l,e⟩ := (scFin_some _ _).mp y
  exact q ((scFin_some _ _).mpr ⟨k,Nat.le.step l,e⟩)

theorem scOne_involution (b : Nat → Bool) (x : Nat × Bool) :
    scOne_turn b (scOne_turn b x) = x := by
  obtain ⟨n,a⟩ := x
  cases a with
  | true =>
    rw [scOne_turn]
    by_cases t : scFin_any n b = true
    · rw [if_pos t,scOne_turn,if_pos t]
    rw [if_neg t]
    cases n with
    | zero => rw [scOne_turn,if_neg t]
    | succ n => rw [scOne_turn,if_neg (scOne_down t),if_neg t]
  | false =>
    cases n with
    | zero =>
      by_cases t : scFin_any 0 b = true
      · rw [scOne_turn,if_pos t,scOne_turn,if_pos t]
      rw [scOne_turn,if_neg t,scOne_turn,if_neg t]
    | succ n =>
      by_cases t : scFin_any n b = true
      · rw [scOne_turn,if_pos t,scOne_turn,if_pos t]
      rw [scOne_turn,if_neg t]
      by_cases u : scFin_any n.succ b = true
      · rw [if_pos u,scOne_turn,if_neg t,if_pos u]
      rw [if_neg u,scOne_turn,if_neg u]

theorem scOne_fixed (b : Nat → Bool) (x : Nat × Bool) :
    scOne_turn b x = x ↔ x.2 = false ∧ scOne_first (fun n => b n = true) x.1 := by
  obtain ⟨n,a⟩ := x
  cases a with
  | true =>
    refine ⟨?_,fun t => Bool.noConfusion t.1⟩
    intro fixed
    rw [scOne_turn] at fixed
    by_cases hit : scFin_any n b = true
    · rw [if_pos hit] at fixed
      exact Bool.noConfusion (congrArg Prod.snd fixed)
    rw [if_neg hit] at fixed
    exact Bool.noConfusion (congrArg Prod.snd fixed)
  | false =>
    change _ ↔ false = false ∧ scOne_first (fun n => b n = true) n
    cases n with
    | zero =>
      constructor
      · intro h
        rw [scOne_turn] at h
        by_cases hit : scFin_any 0 b = true
        · exact ⟨rfl,hit,fun _ lt => (Nat.not_lt_zero _ lt).elim⟩
        rw [if_neg hit] at h
        exact Bool.noConfusion (congrArg Prod.snd h)
      rintro ⟨_,yes,_⟩
      rw [scOne_turn,if_pos (show scFin_any 0 b = true from yes)]
    | succ n =>
      constructor
      · intro h
        rw [scOne_turn] at h
        by_cases prev : scFin_any n b = true
        · rw [if_pos prev] at h
          exact Bool.noConfusion (congrArg Prod.snd h)
        rw [if_neg prev] at h
        by_cases next : scFin_any n.succ b = true
        · exact ⟨rfl,((or_true_iff (scFin_any n b) (b n.succ)).mp next).resolve_left prev,
            fun j lt y => prev ((scFin_some _ _).mpr ⟨j,Nat.le_of_lt_succ lt,y⟩)⟩
        rw [if_neg next] at h
        exact Bool.noConfusion (congrArg Prod.snd h)
      rintro ⟨_,yes,first⟩
      have prev : ¬scFin_any n b = true := by
        intro y
        obtain ⟨i,le,t⟩ := (scFin_some _ _).mp y
        exact first i (Nat.lt_succ_of_le le) t
      rw [scOne_turn,if_neg prev,if_pos ((scFin_some _ _).mpr ⟨_,Nat.le.refl,yes⟩)]

theorem scOne_unique_fixed (b : Nat → Bool) {x y : Nat × Bool}
    (u : scOne_turn b x = x) (v : scOne_turn b y = y) : x=y :=
  Prod.ext (scOne_only ((scOne_fixed b x).mp u).2 ((scOne_fixed b y).mp v).2)
    (((scOne_fixed b x).mp u).1.trans ((scOne_fixed b y).mp v).1.symm)

theorem scOne_point (b : Nat → Bool) :
    (∃ x, scOne_turn b x = x) ↔ (∃ n, b n = true) := by
  constructor
  · rintro ⟨x,e⟩
    exact ⟨_,((scOne_fixed b x).mp e).2.1⟩
  intro yes
  let first := scOne_least b yes
  exact ⟨(first.val,false),(scOne_fixed _ _).mpr ⟨rfl,first.property⟩⟩

theorem scOne_proof_point (φ : NFormula) :
    (∃ x, scOne_turn (scOne_bit φ) x = x) ↔ ∃ p : TraceProof, infer p = some φ :=
  (scOne_point _).trans (scClean_code _).symm

/-- For every original input the all-moving case is excluded. -/
theorem scOne_nonnull (φ : NFormula) (hc : formulaClosed φ = true)
    (hs : traceSupported φ = true) (ρ : Nat → Nat) (ht : numberFormula ρ φ) :
    ¬ ∀ x, scOne_turn (scOne_bit φ) x ≠ x := by
  intro all
  apply scClean_complete_weak φ hc hs ρ ht
  intro h
  obtain ⟨x,f⟩ := (scOne_proof_point φ).mpr h
  exact all x f

/-- The proof-search principle left after proving involutivity, uniqueness
    and non-nullity. The implication asks for a point from those data. -/
def scOne_return : Prop :=
  ∀ φ, formulaClosed φ = true → traceSupported φ = true →
    let T := scOne_turn (scOne_bit φ)
    (¬ ∀ x, T x ≠ x) → ∃ x, T x = x

theorem scOne_return_exact : scOne_complete ↔ scOne_return := by
  constructor
  · intro c φ hc hs T nonnull
    apply (scOne_point _).mpr
    apply (scClean_search_iff (fun _ => 0)).mp
      (fun ψ a b => c ψ a b (fun _ => 0)) φ hc hs
    exact fun deny => nonnull fun x e => deny ((scOne_point _).mp ⟨x,e⟩)
  intro law φ hc hs ρ t
  exact (scOne_proof_point φ).mp (law φ hc hs (scOne_nonnull φ hc hs ρ t))

theorem scOne_derivation_return : scOne_derivation ↔ scOne_return :=
  scOne_agree.trans scOne_return_exact

/-- If the principle is extended to every Boolean stream, its exact
    strength is the full binary version of Markov's principle. -/
theorem scOne_unrestricted :
    (∀ b, (¬ ∀ x, scOne_turn b x ≠ x) → ∃ x, scOne_turn b x = x) ↔
    (∀ b : Nat → Bool, (¬¬ ∃ n, b n = true) → ∃ n, b n = true) := by
  constructor
  · intro d b nn
    apply (scOne_point b).mp
    apply d
    intro all
    apply nn
    intro found
    obtain ⟨x,e⟩ := (scOne_point b).mpr found
    exact all x e
  intro mp b none
  apply (scOne_point b).mpr
  exact mp b (fun no => none fun x e => no ((scOne_point b).mp ⟨x,e⟩))

def scOne_literal (k : Nat) : NFormula := .equal (.lit k) (.lit k)

theorem scOne_separate (k l n : Nat) (x : scOne_bit (scOne_literal k) n = true)
    (y : scOne_bit (scOne_literal l) n = true) : k=l := by
  obtain ⟨p,a,h⟩ := scOne_decode _ _ x
  obtain ⟨q,d,g⟩ := scOne_decode _ _ y
  have e : p = q := Option.some.inj (a.symm.trans d)
  subst q
  have eq : scOne_literal k = scOne_literal l := Option.some.inj (h.symm.trans g)
  exact ATerm.lit.inj (NFormula.equal.inj eq).1

/-- Every finite scan misses true closed equations, even literal
    reflexivities with the same formula shape and no quantifiers. -/
theorem scOne_late (N : Nat) :
    ∃ M, ∀ k, M ≤ k → ∀ n, n ≤ N → scOne_bit (scOne_literal k) n = false := by
  have fresh (n : Nat) : ∃ M, ∀ k, M ≤ k → scOne_bit (scOne_literal k) n = false := by
    cases e : ConstructiveCodecs.decodeTraceProof n with
    | none =>
      refine ⟨0,fun k _ => ?_⟩
      unfold scOne_bit ConstructiveCodecs.checkTraceProofCode
      rw [e]
    | some p =>
      let read : Option NFormula → Nat := fun t =>
        Option.casesOn (motive := fun _ => Nat) t 0 (fun f =>
          NFormula.casesOn (motive := fun _ => Nat) f
            (fun a _ => ATerm.casesOn (motive := fun _ => Nat) a (fun n => n)
              (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0))
            (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0) (fun _ _ => 0))
      refine ⟨(read (infer p)).succ,?_⟩
      intro k le
      cases bit : scOne_bit (scOne_literal k) n with
      | false => rfl
      | true =>
        obtain ⟨q,d,hq⟩ := scOne_decode _ _ bit
        have pq : p = q := Option.some.inj (e.symm.trans d)
        subst q
        have same : read (infer p) = k := congrArg read hq
        rw [same] at le
        exact (Nat.lt_irrefl k le).elim
  induction N with
  | zero =>
    obtain ⟨M,all⟩ := fresh 0
    exact ⟨M,fun k le n z => by rw [Nat.eq_zero_of_le_zero z]; exact all k le⟩
  | succ N ih =>
    obtain ⟨M,prev⟩ := ih
    obtain ⟨L,next⟩ := fresh N.succ
    refine ⟨M+L,?_⟩
    intro k le n lim
    rcases Nat.eq_or_lt_of_le lim with rfl|lt
    · exact next k (Nat.le_trans (Nat.le_add_left _ _) le)
    exact prev k (Nat.le_trans (Nat.le_add_right _ _) le) n (Nat.le_of_lt_succ lt)

/-- No bound on first acceptance that reads only the checker stream
    and is continuous at the all-false stream can work even for literal
    reflexivities. This includes adaptive finite observation at that stream. -/
theorem scOne_obstruction (B : (Nat → Bool) → Nat)
    (localAtNull : ∃ L, ∀ b, (∀ n, n ≤ L → b n = false) → B b = B (fun _ => false)) :
    ¬ ∀ φ, formulaClosed φ = true → traceSupported φ = true →
       numberFormula (fun _ => 0) φ →
       ∃ n, n ≤ B (scOne_bit φ) ∧ scOne_bit φ n = true := by
  rintro bound
  obtain ⟨L,reads⟩ := localAtNull
  let R := B (fun _ => false)
  obtain ⟨M,late⟩ := scOne_late (L+R)
  have fail := late M Nat.le.refl
  obtain ⟨n,le,hit⟩ := bound (scOne_literal M) rfl rfl rfl
  rw [reads _ (fun j hj => fail j (Nat.le_trans hj (Nat.le_add_right _ _)))] at le
  exact Bool.noConfusion ((fail n (Nat.le_trans le (Nat.le_add_left _ _))).symm.trans hit)

def scOne_false : NFormula := .equal (.lit 0) (.lit 1)

theorem scOne_empty : formulaClosed scOne_false = true ∧ traceSupported scOne_false = true ∧
    ∀ n, scOne_bit scOne_false n = false := by
  refine ⟨rfl,rfl,?_⟩
  intro n
  cases bit : scOne_bit scOne_false n with
  | false => rfl
  | true =>
    have h := (scOne_decode _ n bit).property.2
    have bad : (0:Nat) = 1 := trace_sound _ _ h (fun _ => 0)
    exact Nat.noConfusion bad

theorem scOne_unseen (b : Nat → Bool) (x : Nat × Bool)
    (fail : ∀ n, n ≤ x.1 → b n = false) : scOne_turn b x = (x.1,!x.2) := by
  have no : ¬scFin_any x.1 b = true := by
    intro yes
    obtain ⟨j,le,t⟩ := (scFin_some _ _).mp yes
    exact Bool.noConfusion ((fail j le).symm.trans t)
  obtain ⟨n,s⟩ := x
  change ¬scFin_any n b = true at no
  cases s with
  | true => rw [scOne_turn,if_neg no]; rfl
  | false =>
    cases n with
    | zero => rw [scOne_turn,if_neg no]; rfl
    | succ n => rw [scOne_turn,if_neg (scOne_down no),if_neg no]; rfl

/-- For every observation radius and every proposed witness bound, a
    true closed literal equation agrees inside the entire radius with the
    no-solution example. Its unique fixed point is beyond the bound. -/
theorem scOne_late_fixed (L R : Nat) :
    ∃ φ, formulaClosed φ = true ∧ traceSupported φ = true ∧
      numberFormula (fun _ => 0) φ ∧
      (∀ x : Nat × Bool, x.1 ≤ L →
        scOne_turn (scOne_bit φ) x = scOne_turn (scOne_bit scOne_false) x) ∧
      ∃ x, scOne_turn (scOne_bit φ) x = x ∧ R < x.1 := by
  obtain ⟨M,late⟩ := scOne_late (L+R)
  let φ := scOne_literal M
  have fail := late M Nat.le.refl
  refine ⟨φ,rfl,rfl,rfl,?_,?_⟩
  · intro x le
    exact (scOne_unseen _ _ (fun j lt =>
      fail j (Nat.le_trans (Nat.le_trans lt le) (Nat.le_add_right _ _)))).trans
      (scOne_unseen _ _ (fun j _ => scOne_empty.2.2 j)).symm
  obtain ⟨x,h⟩ := (scOne_proof_point φ).mpr (scFin_complete (fun _ => 0) φ rfl
    (scFin_widen (.equal _ _)) rfl)
  refine ⟨x,h,Nat.lt_of_not_ge ?_⟩
  intro le
  exact Bool.noConfusion ((fail x.1 (Nat.le_trans le (Nat.le_add_left _ _))).symm.trans
    ((scOne_fixed _ _).mp h).2.1)

/-- This excludes even an observation-based bound defined only on
    historical inputs, if finite information suffices at the false input. -/
theorem scOne_no_local_bound (B : NFormula → Nat)
    (localAtFalse : ∃ L, ∀ φ, formulaClosed φ = true → traceSupported φ = true →
      (∀ x : Nat × Bool, x.1 ≤ L →
        scOne_turn (scOne_bit φ) x = scOne_turn (scOne_bit scOne_false) x) →
      B φ = B scOne_false) :
    ¬ ∀ φ, formulaClosed φ = true → traceSupported φ = true →
      numberFormula (fun _ => 0) φ →
      ∃ x, scOne_turn (scOne_bit φ) x = x ∧ x.1 ≤ B φ := by
  intro bound
  obtain ⟨L,reads⟩ := localAtFalse
  obtain ⟨φ,hc,hs,ht,same,x,u,lt⟩ := scOne_late_fixed L (B scOne_false)
  obtain ⟨y,v,le⟩ := bound φ hc hs ht
  rw [reads _ hc hs same,scOne_unique_fixed _ v u] at le
  exact Nat.not_lt_of_ge le lt

#print axioms scOne_derivation
#print axioms scOne_complete
#print axioms scOne_agree
#print axioms scOne_search
#print axioms scOne_append
#print axioms scOne_subset
#print axioms scOne_join
#print axioms scOne_bind
#print axioms scOne_cases
#print axioms scOne_dual
#print axioms scOne_hit
#print axioms scOne_first
#print axioms scOne_only
#print axioms scOne_single
#print axioms scOne_ignore
#print axioms scOne_sparse
#print axioms scOne_next
#print axioms scOne_access
#print axioms scOne_scan
#print axioms scOne_least
#print axioms scOne_unique
#print axioms scOne_law
#print axioms scOne_exact
#print axioms scOne_derivation_exact
#print axioms scOne_bit
#print axioms scOne_output
#print axioms scOne_decode
#print axioms scOne_run
#print axioms scOne_canonical
#print axioms scOne_guarded
#print axioms scOne_selector
#print axioms scOne_produce
#print axioms scOne_data
#print axioms scOne_turn
#print axioms scOne_down
#print axioms scOne_involution
#print axioms scOne_fixed
#print axioms scOne_unique_fixed
#print axioms scOne_point
#print axioms scOne_proof_point
#print axioms scOne_nonnull
#print axioms scOne_return
#print axioms scOne_return_exact
#print axioms scOne_derivation_return
#print axioms scOne_unrestricted
#print axioms scOne_literal
#print axioms scOne_separate
#print axioms scOne_late
#print axioms scOne_obstruction
#print axioms scOne_false
#print axioms scOne_empty
#print axioms scOne_unseen
#print axioms scOne_late_fixed
#print axioms scOne_no_local_bound
end Concise.ConstructiveScope
