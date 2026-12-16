import Concise.ConstructiveScope
import Concise.ConstructiveScopeCompleteness
import Concise.ConstructiveWitness

/-! Fresh proofs on the old formula syntax. All occurrences of equality between
propositions are avoided, including in proofs of syntactic substitution laws. -/
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
set_option genInjectivity false
namespace Concise.ConstructiveScope
open Drk.Logicality.NativeArithmetic Drk.Logicality.NativeEquations
open ConstructiveTreeChecker

theorem scClean_nil {xs ys : List Nat} (h : xs ++ ys = []) : xs = [] ∧ ys = [] := by
  cases xs with
  | nil => exact ⟨rfl,h⟩
  | cons j js =>
    change j :: (js ++ ys) = [] at h
    cases h

theorem scClean_take {i j : Nat} (xs : List Nat) (h : j ≠ i) :
    removeRegister i (j :: xs) = j :: removeRegister i xs :=
  if_neg h

theorem scClean_drop (i : Nat) (xs : List Nat) :
    removeRegister i (i :: xs) = removeRegister i xs :=
  if_pos rfl

theorem remove_append_clean (i : Nat) (xs ys : List Nat) :
    removeRegister i (xs ++ ys) = removeRegister i xs ++ removeRegister i ys := by
  induction xs with
  | nil => rfl
  | cons j js ih =>
    change removeRegister i (j :: (js ++ ys)) = _
    by_cases h : j = i
    · subst j
      rw [scClean_drop,scClean_drop,ih]
    rw [scClean_take _ h,scClean_take _ h,ih]
    rfl

theorem remove_absent_clean (i : Nat) (xs : List Nat) (h : i ∉ xs) :
    removeRegister i xs = xs := by
  induction xs with
  | nil => rfl
  | cons j js ih =>
    have hji : j ≠ i := fun e => h ((mem_cons_iff _ _ _).2 (.inl e.symm))
    have hj : i ∉ js := fun hi => h ((mem_cons_iff _ _ _).2 (.inr hi))
    rw [scClean_take _ hji,ih hj]

theorem remove_idempotent_clean (i : Nat) (xs : List Nat) :
    removeRegister i (removeRegister i xs) = removeRegister i xs :=
  remove_absent_clean _ _ (fun h => ((mem_removeRegister _ _ _).mp h).1 rfl)

theorem remove_commute_clean (i j : Nat) (xs : List Nat) :
    removeRegister i (removeRegister j xs) = removeRegister j (removeRegister i xs) := by
  induction xs with
  | nil => rfl
  | cons k ks ih =>
    by_cases ki : k = i
    · subst k
      by_cases ij : i = j
      · subst j
        rfl
      rw [scClean_take _ ij,scClean_drop,scClean_drop,ih]
    by_cases kj : k = j
    · subst k
      rw [scClean_drop,scClean_take _ ki,scClean_drop,ih]
    rw [scClean_take _ kj,scClean_take _ ki,scClean_take _ ki,scClean_take _ kj,ih]

theorem scClean_ref (i n j : Nat) :
    substituteA i (.lit n) (.ref j) = if j = i then .lit n else .ref j := rfl

theorem scClean_bind (i n j : Nat) (body : NFormula) :
    substituteNFormula i n (.existsReg j body) =
    (if j = i then .existsReg j body else .existsReg j (substituteNFormula i n body)) := rfl

theorem termRegisters_substitute_clean (i n : Nat) (a : ATerm) :
    termRegisters (substituteA i (.lit n) a) = removeRegister i (termRegisters a) := by
  induction a with
  | lit m => rfl
  | ref j =>
    change _ = removeRegister i [j]
    rw [scClean_ref]
    by_cases h : j = i
    · subst j
      rw [if_pos rfl,scClean_drop]
      rfl
    rw [if_neg h,scClean_take _ h]
    rfl
  | plus a b ha hb | times a b ha hb =>
    exact (congrArg₂ (fun a b : List Nat => a ++ b) ha hb).trans
      (remove_append_clean i (termRegisters a) (termRegisters b)).symm

theorem formulaRegisters_substitute_clean (i n : Nat) (φ : NFormula) :
    formulaRegisters (substituteNFormula i n φ) = removeRegister i (formulaRegisters φ) := by
  induction φ with
  | equal a b =>
    exact (congrArg₂ (fun a b : List Nat => a ++ b)
      (termRegisters_substitute_clean i n a) (termRegisters_substitute_clean i n b)).trans
        (remove_append_clean i (termRegisters a) (termRegisters b)).symm
  | conj a b ha hb | disj a b ha hb =>
    exact (congrArg₂ (fun a b : List Nat => a ++ b) ha hb).trans
      (remove_append_clean i (formulaRegisters a) (formulaRegisters b)).symm
  | neg a ha => exact ha
  | existsReg j body ih =>
    rw [scClean_bind]
    by_cases h : j = i
    · subst j
      rw [if_pos rfl]
      exact (remove_idempotent_clean i (formulaRegisters body)).symm
    rw [if_neg h]
    exact (congrArg (removeRegister j) ih).trans
      (remove_commute_clean j i (formulaRegisters body))

theorem substituteA_of_not_mem_clean (i n : Nat) (a : ATerm)
    (hi : i ∉ termRegisters a) : substituteA i (.lit n) a = a := by
  induction a with
  | lit m => rfl
  | ref j =>
    have h : j ≠ i := fun e => hi (e ▸ List.Mem.head [])
    rw [scClean_ref,if_neg h]
  | plus a b ha hb =>
    exact congrArg₂ ATerm.plus
      (ha fun x => hi (List.mem_append_left (termRegisters b) x))
      (hb fun x => hi (List.mem_append_right (termRegisters a) x))
  | times a b ha hb =>
    exact congrArg₂ ATerm.times
      (ha fun x => hi (List.mem_append_left (termRegisters b) x))
      (hb fun x => hi (List.mem_append_right (termRegisters a) x))

theorem formulaNodes_substitute_clean (i n : Nat) (φ : NFormula) :
    formulaNodes (substituteNFormula i n φ) = formulaNodes φ := by
  induction φ with
  | equal a b => rfl
  | conj a b ha hb | disj a b ha hb => exact congrArg Nat.succ (congrArg₂ Nat.add ha hb)
  | neg a ha => exact congrArg Nat.succ ha
  | existsReg j body ih =>
    rw [scClean_bind]
    by_cases h : j = i
    · rw [if_pos h]
    rw [if_neg h]
    exact congrArg Nat.succ ih

theorem closedValue_of_registers_nil_clean (ρ : Nat → Nat) (a : ATerm)
    (h : termRegisters a = []) : closedValue a = some (evalNumber ρ a) := by
  induction a with
  | lit n => rfl
  | ref i =>
    change [i] = [] at h
    cases h
  | plus a b ha hb =>
    obtain ⟨x,y⟩ := scClean_nil (xs := termRegisters a) (ys := termRegisters b) h
    rw [closedValue,ha x,hb y]
    rfl
  | times a b ha hb =>
    obtain ⟨x,y⟩ := scClean_nil (xs := termRegisters a) (ys := termRegisters b) h
    rw [closedValue,ha x,hb y]
    rfl

theorem scClean_both {a b : Bool} (ha : a = true) (hb : b = true) :
    (a && b) = true := by rw [ha,hb]; rfl

theorem scClean_no {i : Nat} {xs : List Nat} (h : i ∉ xs) : (!member i xs) = true :=
  congrArg Bool.not ((not_member_iff i xs).mpr h)

theorem scClean_out {i : Nat} {xs : List Nat} (h : (!member i xs) = true) : i ∉ xs := by
  intro mem
  rw [(member_iff i xs).mpr mem] at h
  exact Bool.noConfusion h

theorem check_of_supported_clean {φ : NFormula} (h : Supported φ) : traceSupported φ = true := by
  induction h with
  | equal a b => rfl
  | notEqual a b => rfl
  | notLess k a b ha hb =>
    exact scClean_both (scClean_both (decide_eq_true (Eq.refl k)) (scClean_no ha)) (scClean_no hb)
  | conj ha hb iha ihb | disj ha hb iha ihb => exact scClean_both iha ihb
  | existsReg i h ih => exact ih
  | bounded i k bound hik hi hk h ih =>
    exact scClean_both (scClean_both (scClean_both (scClean_both (scClean_both
      (decide_eq_true (Eq.refl k)) (decide_eq_true (Eq.refl i))) (decide_eq_true hik))
       (scClean_no hi)) (scClean_no hk)) ih

/-- Course-of-values recursion supplies the innermost row proof directly,
    without any separate equality between proposition-valued checks. -/
theorem supported_of_check_clean (φ : NFormula) (h : traceSupported φ = true) : Supported φ := by
  refine NFormula.brecOn (motive := fun ψ => traceSupported ψ = true → Supported ψ) φ ?_ h
  intro ψ ih
  cases ψ with
  | equal a b => exact fun _ => .equal a b
  | conj a b =>
    intro chk
    have g := ConstructiveSoundness.and_true (traceSupported a) (traceSupported b) chk
    exact .conj (ih.1.1 g.1) (ih.2.1 g.2)
  | disj a b =>
    intro chk
    have g := ConstructiveSoundness.and_true (traceSupported a) (traceSupported b) chk
    exact .disj (ih.1.1 g.1) (ih.2.1 g.2)
  | existsReg i body => exact fun chk => .existsReg i (ih.1 chk)
  | neg a =>
    cases a <;> intro chk <;> try exact Bool.noConfusion chk
    case equal a b => exact .notEqual _ _
    case existsReg i body =>
      cases body <;> try exact Bool.noConfusion chk
      case equal a b =>
        cases a <;> try exact Bool.noConfusion chk
        case plus a c =>
          cases a <;> try exact Bool.noConfusion chk
          case plus a r =>
            cases r <;> try exact Bool.noConfusion chk
            case ref r =>
              cases c <;> try exact Bool.noConfusion chk
              case lit m =>
                cases m <;> try exact Bool.noConfusion chk
                case succ m =>
                  cases m <;> try exact Bool.noConfusion chk
                  change (decide (r = i) && !(member i (termRegisters a)) &&
                    !(member i (termRegisters b))) = true at chk
                  obtain ⟨e,hb⟩ := ConstructiveSoundness.and_true _ _ chk
                  obtain ⟨g,ha⟩ := ConstructiveSoundness.and_true _ _ e
                  have ri := of_decide_eq_true g
                  subst r
                  exact .notLess i a b (scClean_out ha) (scClean_out hb)
      case conj a b =>
        cases a <;> try exact Bool.noConfusion chk
        case neg a =>
          cases a <;> try exact Bool.noConfusion chk
          case existsReg k a =>
            cases a <;> try exact Bool.noConfusion chk
            case equal a s =>
              cases a <;> try exact Bool.noConfusion chk
              case plus a c =>
                cases a <;> try exact Bool.noConfusion chk
                case plus bound r =>
                  cases r <;> try exact Bool.noConfusion chk
                  case ref r =>
                    cases c <;> try exact Bool.noConfusion chk
                    case lit m =>
                      cases m <;> try exact Bool.noConfusion chk
                      case succ m =>
                        cases m <;> try exact Bool.noConfusion chk
                        cases s <;> try exact Bool.noConfusion chk
                        case ref s =>
                          cases b <;> try exact Bool.noConfusion chk
                          case neg row =>
                            change (decide (r = k) && decide (s = i) && decide (k ≠ i) &&
                              !(member i (termRegisters bound)) &&
                              !(member k (termRegisters bound)) && traceSupported row) = true at chk
                            obtain ⟨e,hr⟩ := ConstructiveSoundness.and_true _ _ chk
                            obtain ⟨d,hk⟩ := ConstructiveSoundness.and_true _ _ e
                            obtain ⟨c,hi⟩ := ConstructiveSoundness.and_true _ _ d
                            obtain ⟨b,ne⟩ := ConstructiveSoundness.and_true _ _ c
                            obtain ⟨eqr,eqs⟩ := ConstructiveSoundness.and_true _ _ b
                            have rk := of_decide_eq_true eqr
                            have si := of_decide_eq_true eqs
                            subst r
                            subst s
                            exact .bounded i k bound (of_decide_eq_true ne)
                              (scClean_out hi) (scClean_out hk) (ih.2.2.2.2.1 hr)

theorem scClean_keep {k : Nat} {a : ATerm} (h : k ∉ termRegisters a) (i n : Nat) :
    k ∉ termRegisters (substituteA i (.lit n) a) := by
  rw [termRegisters_substitute_clean]
  exact fun v => h ((mem_removeRegister _ _ _).mp v).2

theorem scClean_subLess {k i : Nat} (h : k ≠ i) (n : Nat) (a b : ATerm) :
    substituteNFormula i n (lessAt k a b) =
      lessAt k (substituteA i (.lit n) a) (substituteA i (.lit n) b) := by
  unfold lessAt
  rw [scClean_bind,if_neg h]
  change NFormula.existsReg k (.equal (.plus (.plus (substituteA i (.lit n) a)
    (substituteA i (.lit n) (.ref k))) (.lit 1)) (substituteA i (.lit n) b)) = _
  rw [scClean_ref,if_neg h]

theorem supported_substitute_clean {φ : NFormula} (h : Supported φ) (j n : Nat) :
    Supported (substituteNFormula j n φ) := by
  induction h with
  | equal a b => exact .equal _ _
  | notEqual a b => exact .notEqual _ _
  | notLess k a b ha hb =>
    change Supported (.neg (substituteNFormula j n (lessAt k a b)))
    by_cases hkj : k = j
    · unfold lessAt
      rw [scClean_bind,if_pos hkj]
      exact .notLess k a b ha hb
    rw [scClean_subLess hkj]
    exact .notLess k _ _ (scClean_keep ha j n) (scClean_keep hb j n)
  | conj ha hb iha ihb => exact .conj iha ihb
  | disj ha hb iha ihb => exact .disj iha ihb
  | existsReg i h ih =>
    rw [scClean_bind]
    by_cases hij : i = j
    · rw [if_pos hij]
      exact .existsReg i h
    rw [if_neg hij]
    exact .existsReg i ih
  | @bounded i k bound row hik hi hk h ih =>
    change Supported (.neg (substituteNFormula j n (.existsReg i
      (.conj (.neg (lessAt k bound (.ref i))) (.neg row)))))
    rw [scClean_bind]
    by_cases hij : i = j
    · rw [if_pos hij]
      exact .bounded i k bound hik hi hk h
    rw [if_neg hij]
    change Supported (.neg (.existsReg i (.conj
      (.neg (substituteNFormula j n (lessAt k bound (.ref i))))
      (.neg (substituteNFormula j n row)))))
    by_cases hkj : k = j
    · unfold lessAt
      rw [scClean_bind,if_pos hkj]
      exact .bounded i k bound hik hi hk ih
    rw [scClean_subLess hkj,scClean_ref,if_neg hij]
    exact .bounded i k _ hik (scClean_keep hi j n) (scClean_keep hk j n) ih

open ConstructiveTraceChecker
open ConstructiveSoundness

theorem scClean_lessRegs {k : Nat} {a b : ATerm}
    (ha : k ∉ termRegisters a) (hb : k ∉ termRegisters b) :
    formulaRegisters (lessAt k a b) = termRegisters a ++ termRegisters b := by
  change removeRegister k (((termRegisters a ++ [k]) ++ []) ++ termRegisters b) = _
  rw [remove_append_clean,remove_append_clean,remove_append_clean,scClean_drop,
    remove_absent_clean _ _ ha,remove_absent_clean _ _ hb]
  have nil (xs : List Nat) : xs ++ [] = xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => exact congrArg (List.cons x) ih
  exact congrArg (fun xs => xs ++ termRegisters b)
    ((nil (termRegisters a ++ [])).trans (nil (termRegisters a)))

theorem scClean_boundRegs {i k : Nat} {bound : ATerm} (row : NFormula)
    (hik : k ≠ i) (hi : i ∉ termRegisters bound) (hk : k ∉ termRegisters bound) :
    formulaRegisters (boundedAt i k bound row) =
      termRegisters bound ++ removeRegister i (formulaRegisters row) := by
  have href : k ∉ termRegisters (.ref i) := by
    intro g
    cases (mem_cons_iff k i []).mp g with
    | inl h => exact hik h
    | inr h => exact List.not_mem_nil h
  change removeRegister i (formulaRegisters (lessAt k bound (.ref i)) ++ formulaRegisters row) = _
  rw [scClean_lessRegs hk href,remove_append_clean,remove_append_clean,remove_absent_clean _ _ hi]
  change (termRegisters bound ++ removeRegister i [i]) ++ _ = _
  rw [scClean_drop]
  have nil (xs : List Nat) : xs ++ [] = xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => exact congrArg (List.cons x) ih
  exact congrArg (fun xs => xs ++ removeRegister i (formulaRegisters row)) (nil (termRegisters bound))

theorem scClean_lessIntro (ρ : Nat → Nat) (k : Nat) (a b : ATerm) (m n : Nat)
    (ha : closedValue a = some m) (hb : closedValue b = some n)
    (hlt : m < n) : numberFormula ρ (lessAt k a b) := by
  obtain ⟨v,h⟩ := le_add_witness hlt
  refine ⟨v,?_⟩
  exact (congrArg (fun x => x + 1) (congrArg₂ Nat.add
    (eval_closed (Function.update ρ k v) a m ha) (Function.update_self k v ρ))).trans
    ((Nat.add_right_comm m v 1).trans (h.symm.trans (eval_closed (Function.update ρ k v) b n hb).symm))

theorem scClean_boundElim (ρ : Nat → Nat) (i k : Nat) (bound : ATerm)
    (row : NFormula) (B : Nat) (hb : closedValue bound = some B) (hk : k ≠ i)
    (ht : numberFormula ρ (boundedAt i k bound row)) (j : Nat) (hj : j ≤ B) :
    ¬¬ numberFormula (Function.update ρ i j) row := by
  intro f
  apply ht
  refine ⟨j,?_,f⟩
  rintro ⟨v,hv⟩
  have hi := (Function.update_of_ne hk.symm v (Function.update ρ i j)).trans
    (Function.update_self i j ρ)
  have e : B + v + 1 = j :=
    (congrArg (fun x => x + 1) (congrArg₂ Nat.add
      (eval_closed (Function.update (Function.update ρ i j) k v) bound B hb)
      (Function.update_self k v (Function.update ρ i j)))).symm.trans (hv.trans hi)
  exact Nat.not_lt_of_ge hj (e ▸ Nat.lt_succ_of_le (Nat.le_add_right B v))

theorem scClean_equal (ρ : Nat → Nat) (a b : ATerm)
    (ha : termRegisters a = []) (hb : termRegisters b = [])
    (ht : evalNumber ρ a = evalNumber ρ b) :
    infer (.base (.eq (.closed (a,b)))) = some (.equal a b) := by
  have hc : checkClosedConstructive (a,b) = true := by
    change OptionLeafCore.checkEq (closedValue a) (closedValue b) = true
    rw [closedValue_of_registers_nil_clean ρ _ ha,closedValue_of_registers_nil_clean ρ _ hb,ht]
    exact decide_eq_true (Eq.refl (evalNumber ρ b))
  have me : inferAProofConstructive (.closed (a,b)) = some (a,b) := if_pos hc
  change (do
    let e ← inferAProofConstructive (.closed (a,b))
    pure (NFormula.equal e.1 e.2)) = _
  rw [me]
  rfl

theorem scClean_unequal (ρ : Nat → Nat) (a b : ATerm)
    (ha : termRegisters a = []) (hb : termRegisters b = [])
    (ht : evalNumber ρ a ≠ evalNumber ρ b) :
    infer (.base (.neqClosed a b)) = some (.neg (.equal a b)) := by
  have hc : checkClosedNeConstructive a b = true := by
    change OptionLeafCore.checkNe (closedValue a) (closedValue b) = true
    rw [closedValue_of_registers_nil_clean ρ _ ha,closedValue_of_registers_nil_clean ρ _ hb]
    exact decide_eq_true ht
  exact if_pos hc

theorem scClean_finite (M : Prop → Prop) (put : ∀ {A}, A → M A)
    (bind : ∀ {A B}, M A → (A → M B) → M B) (P : Nat → Prop) (n : Nat)
    (h : ∀ j, j < n → M (P j)) : M (∀ j, j < n → P j) := by
  induction n with
  | zero => exact put (fun j hj => (Nat.not_lt_zero j hj).elim)
  | succ n ih =>
    apply bind (ih (fun j hj => h j (Nat.lt_succ_of_lt hj)))
    intro prior
    apply bind (h n (Nat.lt_succ_self n))
    intro last
    apply put
    intro j hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|lt
    · exact last
    exact prior j lt

/-- The only use of stability below is at instantiated bounded rows.
    The same structural proof constructs either actual or double-negated evidence. -/
theorem scClean_build (M : Prop → Prop) (put : ∀ {A}, A → M A)
    (bind : ∀ {A B}, M A → (A → M B) → M B)
    (ρ : Nat → Nat)
    (recover : ∀ φ, Supported φ → formulaRegisters φ = [] →
      (¬¬numberFormula ρ φ) → M (numberFormula ρ φ))
    (φ : NFormula) (hs : Supported φ) (hc : formulaRegisters φ = [])
    (ht : numberFormula ρ φ) :
    M (∃ p : TraceProof, infer p = some φ) := by
  suffices gen : ∀ n ψ, formulaNodes ψ = n → Supported ψ → formulaRegisters ψ = [] →
      numberFormula ρ ψ → M (∃ p : TraceProof, infer p = some ψ) from
    gen _ φ rfl hs hc ht
  intro n
  refine Nat.strongRecOn n ?_
  intro n ih ψ hn hs hc ht
  subst n
  cases hs with
  | equal a b =>
    obtain ⟨ca,cb⟩ := scClean_nil (xs := termRegisters a) (ys := termRegisters b) hc
    exact put ⟨_,scClean_equal ρ a b ca cb ht⟩
  | notEqual a b =>
    obtain ⟨ca,cb⟩ := scClean_nil (xs := termRegisters a) (ys := termRegisters b) hc
    exact put ⟨_,scClean_unequal ρ a b ca cb ht⟩
  | notLess k a b ha hb =>
    obtain ⟨ca,cb⟩ := scClean_nil ((scClean_lessRegs ha hb).symm.trans hc)
    have va := closedValue_of_registers_nil_clean ρ a ca
    have vb := closedValue_of_registers_nil_clean ρ b cb
    have le : evalNumber ρ b ≤ evalNumber ρ a :=
      Nat.le_of_not_gt (fun g => ht (scClean_lessIntro ρ k a b _ _ va vb g))
    exact put ⟨_,infer_closed_of_values k a b _ _ va vb le⟩
  | @conj a b ha hb =>
    obtain ⟨ca,cb⟩ := scClean_nil (xs := formulaRegisters a) (ys := formulaRegisters b) hc
    apply bind (ih _ (Nat.lt_succ_of_le (Nat.le_add_right (formulaNodes a) (formulaNodes b)))
      a rfl ha ca ht.1)
    rintro ⟨pa,ea⟩
    apply bind (ih _ (Nat.lt_succ_of_le (Nat.le_add_left (formulaNodes b) (formulaNodes a)))
      b rfl hb cb ht.2)
    rintro ⟨pb,eb⟩
    exact put ⟨.conj pa pb,by rw [infer_conj,ea,eb]; rfl⟩
  | @disj a b ha hb =>
    obtain ⟨ca,cb⟩ := scClean_nil (xs := formulaRegisters a) (ys := formulaRegisters b) hc
    cases ht with
    | inl g =>
      apply bind (ih _ (Nat.lt_succ_of_le (Nat.le_add_right (formulaNodes a) (formulaNodes b)))
        a rfl ha ca g)
      rintro ⟨pa,ea⟩
      exact put ⟨.disjLeft pa b,by rw [infer_left,ea]; rfl⟩
    | inr g =>
      apply bind (ih _ (Nat.lt_succ_of_le (Nat.le_add_left (formulaNodes b) (formulaNodes a)))
        b rfl hb cb g)
      rintro ⟨pb,eb⟩
      exact put ⟨.disjRight a pb,by rw [infer_right,eb]; rfl⟩
  | @existsReg i body h =>
    obtain ⟨j,hj⟩ := ht
    have cs := (formulaRegisters_substitute_clean i j body).trans hc
    have ts := (formula_substitution ρ i j body).mpr hj
    apply bind (ih _ (Nat.lt_succ_self (formulaNodes body)) _ (formulaNodes_substitute_clean i j body)
      (supported_substitute_clean h i j) cs ts)
    rintro ⟨p,e⟩
    apply put
    refine ⟨.existsIntro i j body p,?_⟩
    rw [infer_exists,e]
    exact if_pos (Eq.refl (substituteNFormula i j body))
  | @bounded i k b row hik hi hk hs =>
    obtain ⟨cb,cr⟩ := scClean_nil ((scClean_boundRegs row hik hi hk).symm.trans hc)
    let B := evalNumber ρ b
    have hb : closedValue b = some B := closedValue_of_registers_nil_clean ρ b cb
    have smaller : formulaNodes row < formulaNodes (boundedAt i k b row) := by
      have g := Nat.le_add_left (formulaNodes row + 1) (formulaNodes (.neg (lessAt k b (.ref i))))
      exact Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt g))
    have each (j : Nat) (hj : j < B+1) :
        M (∃ p : TraceProof, infer p = some (substituteNFormula i j row)) := by
      have cs := (formulaRegisters_substitute_clean i j row).trans cr
      have sub := supported_substitute_clean hs i j
      have nn := scClean_boundElim ρ i k b row B hb hik ht j (Nat.le_of_lt_succ hj)
      have dt : ¬¬ numberFormula ρ (substituteNFormula i j row) :=
        fun deny => nn (fun t => deny ((formula_substitution ρ i j row).mpr t))
      exact bind (recover _ sub cs dt) (fun t =>
        ih _ smaller _ (formulaNodes_substitute_clean i j row) sub cs t)
    apply bind (scClean_finite M put bind
      (fun j => ∃ p : TraceProof, infer p = some (substituteNFormula i j row)) (B+1) each)
    intro hall
    obtain ⟨children,len,check⟩ := children_from_derivations i row 0 (B+1)
      (fun j hj => by rw [Nat.zero_add]; exact hall j hj)
    apply put
    refine ⟨.bounded i k b row children,?_⟩
    rw [infer_bounded,hb]
    change (if k ≠ i ∧ children.length = B+1 ∧ checkChildren i row 0 children = true
      then some (boundedAt i k b row) else none) = _
    exact if_pos ⟨hik,len,check⟩

theorem scClean_weak (φ : NFormula) (hs : Supported φ)
    (hclosed : formulaRegisters φ = []) (ρ : Nat → Nat) (htrue : numberFormula ρ φ) :
    ¬¬ ∃ p : TraceProof, infer p = some φ :=
  scClean_build (fun A => ¬¬ A) (fun x d => d x) (fun h f d => h (fun x => f x d))
    ρ (fun _ _ _ h => h) φ hs hclosed htrue

/-- An ordinary arithmetic leaf cannot produce the bounded syntax. -/
theorem scClean_noBase (q : NProof) (i k : Nat) (b : ATerm) (row : NFormula)
    (h : inferNProofConstructive q = some (boundedAt i k b row)) : False := by
  cases q with
  | eq t =>
    obtain ⟨_,_,he⟩ := bind_some _ _ _ h
    cases Option.some.inj he
  | neqClosed x y =>
    obtain ⟨_,he⟩ := if_some _ (NFormula.neg (.equal x y)) _ h
    cases NFormula.neg.inj he
  | conj p q =>
    obtain ⟨_,_,hr⟩ := bind_some _ _ _ h
    obtain ⟨_,_,he⟩ := bind_some _ _ _ hr
    cases Option.some.inj he
  | disjLeft p ψ =>
    obtain ⟨_,_,he⟩ := bind_some _ _ _ h
    cases Option.some.inj he
  | disjRight ψ p =>
    obtain ⟨_,_,he⟩ := bind_some _ _ _ h
    cases Option.some.inj he
  | existsIntro j n body p =>
    obtain ⟨_,_,hr⟩ := bind_some _ _ _ h
    obtain ⟨_,he⟩ := if_some _ (NFormula.existsReg j body) _ hr
    cases he
  | allIntro j p =>
    obtain ⟨_,_,he⟩ := bind_some _ _ _ h
    cases (NFormula.existsReg.inj (NFormula.neg.inj (Option.some.inj he))).2

/-- A proof of a bounded test necessarily includes an accepted child at zero. -/
theorem scClean_child (p : TraceProof) (i k : Nat) (b : ATerm) (row : NFormula)
    (h : infer p = some (boundedAt i k b row)) :
    ∃ q : TraceProof, infer q = some (substituteNFormula i 0 row) := by
  cases p with
  | base q => exact (scClean_noBase q i k b row h).elim
  | closedNotLess j a c =>
    change (do
      let m ← closedValue a
      let n ← closedValue c
      if n ≤ m then some (NFormula.neg (lessAt j a c)) else none) = _ at h
    obtain ⟨_,_,hr⟩ := bind_some _ _ _ h
    obtain ⟨_,_,ht⟩ := bind_some _ _ _ hr
    obtain ⟨_,he⟩ := if_some _ (NFormula.neg (lessAt j a c)) _ ht
    cases (NFormula.existsReg.inj (NFormula.neg.inj he)).2
  | conj p q =>
    obtain ⟨_,_,hr⟩ := bind_some _ _ _ h
    obtain ⟨_,_,he⟩ := bind_some _ _ _ hr
    cases Option.some.inj he
  | disjLeft p ψ =>
    obtain ⟨_,_,he⟩ := bind_some _ _ _ h
    cases Option.some.inj he
  | disjRight ψ p =>
    obtain ⟨_,_,he⟩ := bind_some _ _ _ h
    cases Option.some.inj he
  | existsIntro j n body p =>
    obtain ⟨_,_,hr⟩ := bind_some _ _ _ h
    obtain ⟨_,he⟩ := if_some _ (NFormula.existsReg j body) _ hr
    cases he
  | bounded j l a r ps =>
    obtain ⟨m,_,ht⟩ := bind_some _ _ _ h
    obtain ⟨hc,he⟩ := if_some _ (boundedAt j l a r) _ ht
    obtain ⟨ji,g⟩ := NFormula.existsReg.inj (NFormula.neg.inj he)
    have rr := NFormula.neg.inj (NFormula.conj.inj g).2
    subst j
    subst r
    cases ps with
    | nil => exact (Nat.noConfusion hc.2.1)
    | cons q qs =>
      have good := hc.2.2
      rw [children_cons] at good
      exact ⟨q,of_decide_eq_true (and_true _ _ good).1⟩

theorem scClean_fresh (i n : Nat) (φ : NFormula)
    (h : i ∉ formulaRegisters φ) : substituteNFormula i n φ = φ := by
  induction φ with
  | equal a b =>
    exact congrArg₂ NFormula.equal
      (substituteA_of_not_mem_clean i n a fun x => h (List.mem_append_left (termRegisters b) x))
      (substituteA_of_not_mem_clean i n b fun x => h (List.mem_append_right (termRegisters a) x))
  | conj a b ha hb =>
    exact congrArg₂ NFormula.conj
      (ha fun x => h (List.mem_append_left (formulaRegisters b) x))
      (hb fun x => h (List.mem_append_right (formulaRegisters a) x))
  | disj a b ha hb =>
    exact congrArg₂ NFormula.disj
      (ha fun x => h (List.mem_append_left (formulaRegisters b) x))
      (hb fun x => h (List.mem_append_right (formulaRegisters a) x))
  | neg a ha => exact congrArg NFormula.neg (ha h)
  | existsReg j body ih =>
    rw [scClean_bind]
    by_cases ji : j = i
    · exact if_pos ji
    rw [if_neg ji]
    exact congrArg (NFormula.existsReg j)
      (ih fun x => h ((mem_removeRegister j i _).mpr ⟨fun e => ji e.symm,x⟩))

theorem scClean_closed (φ : NFormula) : formulaClosed φ = true ↔ formulaRegisters φ = [] := by
  unfold formulaClosed
  cases formulaRegisters φ with
  | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | cons j js => exact ⟨fun h => Bool.noConfusion h, fun h => by cases h⟩

theorem scClean_checked (φ : NFormula) : traceSupported φ = true ↔ Supported φ :=
  ⟨supported_of_check_clean φ,check_of_supported_clean⟩

theorem scClean_complete_weak (φ : NFormula) (hclosed : formulaClosed φ = true)
    (hsupported : traceSupported φ = true) (ρ : Nat → Nat) (htrue : numberFormula ρ φ) :
    ¬¬ ∃ p : TraceProof, infer p = some φ :=
  scClean_weak φ ((scClean_checked φ).mp hsupported) ((scClean_closed φ).mp hclosed) ρ htrue

/-- Forcing all bounded checks to return actual proof trees already
    forces stability of closed supported truth at bound zero. -/
theorem scClean_derivation_iff (ρ : Nat → Nat) :
    (∀ φ, Supported φ → formulaRegisters φ = [] → numberFormula ρ φ →
      ∃ p : TraceProof, infer p = some φ) ↔
    (∀ φ, Supported φ → formulaRegisters φ = [] →
      (¬¬ numberFormula ρ φ) → numberFormula ρ φ) := by
  constructor
  · intro derive φ hs hc nn
    have fresh (j : Nat) : substituteNFormula 0 j φ = φ :=
      scClean_fresh 0 j φ (by rw [hc]; exact List.not_mem_nil)
    have nz : (1 : Nat) ≠ 0 := fun h => Nat.noConfusion h
    have lo : 0 ∉ termRegisters (.lit 0) := List.not_mem_nil
    have hi : 1 ∉ termRegisters (.lit 0) := List.not_mem_nil
    have cs : formulaRegisters (boundedAt 0 1 (.lit 0) φ) = [] := by
      rw [scClean_boundRegs φ nz lo hi,hc]
      rfl
    have ts : numberFormula ρ (boundedAt 0 1 (.lit 0) φ) := by
      rintro ⟨j,_,neg⟩
      apply nn
      intro truth
      apply neg
      apply (formula_substitution ρ 0 j φ).mp
      rw [fresh]
      exact truth
    obtain ⟨p,hp⟩ := derive _ (.bounded 0 1 (.lit 0) nz lo hi hs) cs ts
    obtain ⟨q,hq⟩ := scClean_child _ _ _ _ _ hp
    rw [fresh] at hq
    exact trace_sound q φ hq ρ
  intro stable
  exact scClean_build (fun A => A) (fun x => x) (fun h f => f h) ρ stable

theorem scClean_complete_iff (ρ : Nat → Nat) :
    (∀ φ, formulaClosed φ = true → traceSupported φ = true → numberFormula ρ φ →
      ∃ p : TraceProof, infer p = some φ) ↔
    (∀ φ, Supported φ → formulaRegisters φ = [] →
      (¬¬ numberFormula ρ φ) → numberFormula ρ φ) := by
  apply Iff.trans _ (scClean_derivation_iff ρ)
  exact ⟨fun d φ hs hc => d φ ((scClean_closed φ).mpr hc) ((scClean_checked φ).mpr hs),
    fun d φ hc hs => d φ ((scClean_checked φ).mp hs) ((scClean_closed φ).mp hc)⟩

theorem scClean_code (φ : NFormula) :
    (∃ p : TraceProof, infer p = some φ) ↔
    ∃ n : Nat, ConstructiveCodecs.checkTraceProofCode n (encodeNFormula φ) = true := by
  constructor
  · rintro ⟨p,h⟩
    exact ⟨_,(ConstructiveWitness.accepted_encoded_structural p φ).mpr h⟩
  rintro ⟨n,h⟩
  unfold ConstructiveCodecs.checkTraceProofCode at h
  rw [ConstructiveRoundtrip.decodeNFormula_encode] at h
  cases e : ConstructiveCodecs.decodeTraceProof n with
  | none =>
    rw [e] at h
    exact Bool.noConfusion h
  | some p =>
    rw [e] at h
    exact ⟨p,(accepted_iff_infer p φ).mp h⟩

/-- The remaining unrestricted completeness assertion coincides exactly with
    double-negation elimination for success of the existing Boolean code search,
    restricted to closed, supported inputs. -/
theorem scClean_search_iff (ρ : Nat → Nat) :
    (∀ φ, formulaClosed φ = true → traceSupported φ = true → numberFormula ρ φ →
      ∃ p : TraceProof, infer p = some φ) ↔
    (∀ φ, formulaClosed φ = true → traceSupported φ = true →
      (¬¬ ∃ n : Nat, ConstructiveCodecs.checkTraceProofCode n (encodeNFormula φ) = true) →
      ∃ n : Nat, ConstructiveCodecs.checkTraceProofCode n (encodeNFormula φ) = true) := by
  constructor
  · intro d φ hc hs nn
    apply (scClean_code φ).mp
    apply d φ hc hs
    apply (scClean_complete_iff ρ).mp d φ ((scClean_checked φ).mp hs) ((scClean_closed φ).mp hc)
    intro deny
    apply nn
    intro witness
    obtain ⟨p,h⟩ := (scClean_code φ).mpr witness
    exact deny (trace_sound p φ h ρ)
  intro recover φ hc hs ht
  apply (scClean_code φ).mpr
  apply recover φ hc hs
  exact fun deny => scClean_complete_weak φ hc hs ρ ht (fun p => deny ((scClean_code φ).mp p))

#print axioms scClean_nil
#print axioms scClean_take
#print axioms scClean_drop
#print axioms remove_append_clean
#print axioms remove_absent_clean
#print axioms remove_idempotent_clean
#print axioms remove_commute_clean
#print axioms scClean_ref
#print axioms scClean_bind
#print axioms termRegisters_substitute_clean
#print axioms formulaRegisters_substitute_clean
#print axioms substituteA_of_not_mem_clean
#print axioms formulaNodes_substitute_clean
#print axioms closedValue_of_registers_nil_clean
#print axioms scClean_both
#print axioms scClean_no
#print axioms scClean_out
#print axioms check_of_supported_clean
#print axioms supported_of_check_clean
#print axioms scClean_keep
#print axioms scClean_subLess
#print axioms supported_substitute_clean
#print axioms scClean_lessRegs
#print axioms scClean_boundRegs
#print axioms scClean_lessIntro
#print axioms scClean_boundElim
#print axioms scClean_equal
#print axioms scClean_unequal
#print axioms scClean_finite
#print axioms scClean_build
#print axioms scClean_weak
#print axioms scClean_noBase
#print axioms scClean_child
#print axioms scClean_fresh
#print axioms scClean_closed
#print axioms scClean_checked
#print axioms scClean_complete_weak
#print axioms scClean_derivation_iff
#print axioms scClean_complete_iff
#print axioms scClean_code
#print axioms scClean_search_iff
end Concise.ConstructiveScope

