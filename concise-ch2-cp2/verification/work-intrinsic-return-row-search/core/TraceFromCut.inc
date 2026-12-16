namespace Concise.ConstructiveScope
open Drk.Logicality.NativeArithmetic
open ConstructiveTreeChecker ConstructiveTraceChecker ConstructiveSoundness

theorem scCap_skip {j i : Nat} (h : i = j) (n : Nat) (φ : NFormula) :
    substituteNFormula j n (.existsReg i φ) = .existsReg i φ :=
  (scClean_bind j n i φ).trans (if_pos h)

theorem scCap_pass {j i : Nat} (h : i ≠ j) (n : Nat) (φ : NFormula) :
    substituteNFormula j n (.existsReg i φ) =
      .existsReg i (substituteNFormula j n φ) :=
  (scClean_bind j n i φ).trans (if_neg h)

/-- The extra guard for a witness through B mentions only the bound
    register i freely. Its own successor register may shadow j. -/
theorem scCap_guard {i j : Nat} (ne : i ≠ j) (n B : Nat) :
    substituteNFormula j n (lessAt i.succ (.lit B) (.ref i)) =
      lessAt i.succ (.lit B) (.ref i) := by
  by_cases s : i.succ = j
  · exact scCap_skip s n _
  have refi : substituteA j (.lit n) (.ref i) = .ref i :=
    (scClean_ref j n i).trans (if_neg ne)
  exact (scClean_subLess s n (.lit B) (.ref i)).trans
    (congrArg (lessAt i.succ (.lit B)) refi)

/-- Substitution of a numeral commutes with a common cap on positive
    existential choices. The original bounded guard is copied intact
    by the cut and therefore needs no renaming. -/
theorem scCap_sub {φ : NFormula} (h : Supported φ) (i n B : Nat) :
    scFin_cut B (substituteNFormula i n φ) = substituteNFormula i n (scFin_cut B φ) := by
  induction h with
  | equal a b => rfl
  | notEqual a b => rfl
  | notLess k a b _ _ =>
    change scFin_cut B (.neg (substituteNFormula i n (lessAt k a b))) =
      .neg (substituteNFormula i n (lessAt k a b))
    have same (u : NFormula) (x y : ATerm) (e : u = lessAt k x y) :
        scFin_cut B (.neg u) = .neg u := by
      subst u
      rfl
    by_cases ki : k = i
    · exact same _ a b (scCap_skip ki n _)
    exact same _ _ _ (scClean_subLess ki n a b)
  | @conj a b _ _ ha hb =>
    change NFormula.conj (scFin_cut B (substituteNFormula i n a))
      (scFin_cut B (substituteNFormula i n b)) =
      .conj (substituteNFormula i n (scFin_cut B a)) (substituteNFormula i n (scFin_cut B b))
    rw [ha,hb]
  | @disj a b _ _ ha hb =>
    change NFormula.disj (scFin_cut B (substituteNFormula i n a))
      (scFin_cut B (substituteNFormula i n b)) =
      .disj (substituteNFormula i n (scFin_cut B a)) (substituteNFormula i n (scFin_cut B b))
    rw [ha,hb]
  | @existsReg j body _ ih =>
    let g := NFormula.neg (lessAt j.succ (.lit B) (.ref j))
    change scFin_cut B (substituteNFormula i n (.existsReg j body)) =
      substituteNFormula i n (.existsReg j (.conj g (scFin_cut B body)))
    by_cases ji : j = i
    · exact (congrArg (scFin_cut B) (scCap_skip ji n body)).trans
        (scCap_skip ji n (.conj g (scFin_cut B body))).symm
    rw [scCap_pass ji n body,scCap_pass ji n (.conj g (scFin_cut B body))]
    change NFormula.existsReg j (.conj g (scFin_cut B (substituteNFormula i n body))) =
      .existsReg j (.conj (.neg (substituteNFormula i n (lessAt j.succ (.lit B) (.ref j))))
        (substituteNFormula i n (scFin_cut B body)))
    exact (congrArg (fun x => NFormula.existsReg j (.conj g x)) ih).trans
      (congrArg (fun u => NFormula.existsReg j
        (.conj (.neg u) (substituteNFormula i n (scFin_cut B body)))) (scCap_guard ji n B).symm)
  | @bounded j k b row _ _ _ _ ih =>
    let g := NFormula.neg (lessAt k b (.ref j))
    change scFin_cut B (.neg (substituteNFormula i n (.existsReg j (.conj g (.neg row))))) =
      .neg (substituteNFormula i n (.existsReg j (.conj g (.neg (scFin_cut B row)))))
    by_cases ji : j = i
    · exact (congrArg (fun u => scFin_cut B (.neg u))
        (scCap_skip ji n (.conj g (.neg row)))).trans
        (congrArg NFormula.neg (scCap_skip ji n (.conj g (.neg (scFin_cut B row)))).symm)
    rw [scCap_pass ji n (.conj g (.neg row)),
      scCap_pass ji n (.conj g (.neg (scFin_cut B row)))]
    exact congrArg (fun u => NFormula.neg (.existsReg j
      (.conj (substituteNFormula i n g) (.neg u)))) ih

theorem scCap_instantiate {φ : NFormula} (h : Supported φ) (ρ : Nat → Nat) (i n B : Nat)
    (ht : numberFormula (Function.update ρ i n) (scFin_cut B φ)) :
    numberFormula ρ (scFin_cut B (substituteNFormula i n φ)) := by
  rw [scCap_sub h]
  exact (formula_substitution ρ i n (scFin_cut B φ)).mpr ht

/-- Assemble every checked child of a bounded row, retaining the same
    cap on existential choices throughout that list. -/
theorem scCap_children (i : Nat) (row : NFormula) (start count B : Nat)
    (h : ∀ j, j < count → ∃ p : TraceProof,
      infer p = some (substituteNFormula i (start+j) row) ∧ scTrace_weight p ≤ B) :
    ∃ ps : List TraceProof, ps.length = count ∧ checkChildren i row start ps = true ∧
      scTrace_weights ps ≤ B := by
  induction count generalizing start with
  | zero => exact ⟨[],rfl,rfl,Nat.zero_le _⟩
  | succ count ih =>
    obtain ⟨p,hp,wp⟩ := h 0 (Nat.zero_lt_succ count)
    have tail : ∀ j, j < count → ∃ p : TraceProof,
        infer p = some (substituteNFormula i ((start+1)+j) row) ∧ scTrace_weight p ≤ B := by
      intro j hj
      obtain ⟨q,hq,wq⟩ := h (j+1) (Nat.succ_lt_succ hj)
      have e : start+(j+1) = (start+1)+j :=
        (congrArg (fun n => start+n) (Nat.add_comm j 1)).trans (Nat.add_assoc start 1 j).symm
      exact ⟨q,e ▸ hq,wq⟩
    obtain ⟨ps,hlen,hps,wps⟩ := ih (start+1) tail
    refine ⟨p::ps,congrArg Nat.succ hlen,?_,scTrace_join wp wps⟩
    have hd : decide (infer p = some (substituteNFormula i start row)) = true :=
      decide_eq_true hp
    change (decide (infer p = some (substituteNFormula i start row)) &&
      checkChildren i row (start+1) ps) = true
    exact (congrArg (fun v => v && checkChildren i row (start+1) ps) hd).trans hps

/-- A successful finite arithmetic test supplies an accepted trace of the
    original formula. The extra guards disappear from the result. Only
    evaluation of capped rows is needed to discharge double negations. -/
theorem scCap_bounded (ρ : Nat → Nat) (φ : NFormula) (hs : Supported φ)
    (hc : formulaRegisters φ = []) (B : Nat) (ht : numberFormula ρ (scFin_cut B φ)) :
    ∃ p : TraceProof, ConstructiveTraceChecker.infer p = some φ ∧ scTrace_weight p ≤ B := by
  suffices gen : ∀ n ψ, formulaNodes ψ = n → Supported ψ → formulaRegisters ψ = [] →
      numberFormula ρ (scFin_cut B ψ) → ∃ p : TraceProof, infer p = some ψ ∧ scTrace_weight p ≤ B from
    gen _ φ rfl hs hc ht
  intro n
  refine Nat.strongRecOn n ?_
  intro n ih ψ hn hs hc ht
  subst n
  cases hs with
  | equal a b =>
    obtain ⟨ca,cb⟩ := scClean_nil (xs := termRegisters a) (ys := termRegisters b) hc
    exact ⟨.base (.eq (.closed (a,b))),scClean_equal ρ a b ca cb ht,Nat.zero_le _⟩
  | notEqual a b =>
    obtain ⟨ca,cb⟩ := scClean_nil (xs := termRegisters a) (ys := termRegisters b) hc
    exact ⟨.base (.neqClosed a b),scClean_unequal ρ a b ca cb ht,Nat.zero_le _⟩
  | notLess k a b ha hb =>
    obtain ⟨ca,cb⟩ := scClean_nil ((scClean_lessRegs ha hb).symm.trans hc)
    have va := closedValue_of_registers_nil_clean ρ a ca
    have vb := closedValue_of_registers_nil_clean ρ b cb
    have le : evalNumber ρ b ≤ evalNumber ρ a :=
      Nat.le_of_not_gt (fun g => ht (scClean_lessIntro ρ k a b _ _ va vb g))
    exact ⟨.closedNotLess k a b,infer_closed_of_values k a b _ _ va vb le,Nat.zero_le _⟩
  | @conj a b ha hb =>
    obtain ⟨ca,cb⟩ := scClean_nil (xs := formulaRegisters a) (ys := formulaRegisters b) hc
    change numberFormula ρ (scFin_cut B a) ∧ numberFormula ρ (scFin_cut B b) at ht
    obtain ⟨pa,ea,wa⟩ := ih _ (Nat.lt_succ_of_le (Nat.le_add_right (formulaNodes a) (formulaNodes b)))
      a rfl ha ca ht.1
    obtain ⟨pb,eb,wb⟩ := ih _ (Nat.lt_succ_of_le (Nat.le_add_left (formulaNodes b) (formulaNodes a)))
      b rfl hb cb ht.2
    exact ⟨.conj pa pb,(by rw [infer_conj,ea,eb]; rfl),scTrace_join wa wb⟩
  | @disj a b ha hb =>
    obtain ⟨ca,cb⟩ := scClean_nil (xs := formulaRegisters a) (ys := formulaRegisters b) hc
    change numberFormula ρ (scFin_cut B a) ∨ numberFormula ρ (scFin_cut B b) at ht
    cases ht with
    | inl g =>
      obtain ⟨pa,ea,wa⟩ := ih _ (Nat.lt_succ_of_le (Nat.le_add_right (formulaNodes a) (formulaNodes b)))
        a rfl ha ca g
      exact ⟨.disjLeft pa b,(by rw [infer_left,ea]; rfl),wa⟩
    | inr g =>
      obtain ⟨pb,eb,wb⟩ := ih _ (Nat.lt_succ_of_le (Nat.le_add_left (formulaNodes b) (formulaNodes a)))
        b rfl hb cb g
      exact ⟨.disjRight a pb,(by rw [infer_right,eb]; rfl),wb⟩
  | @existsReg i body h =>
    change ∃ j, numberFormula (Function.update ρ i j) (.neg (lessAt i.succ (.lit B) (.ref i))) ∧
      numberFormula (Function.update ρ i j) (scFin_cut B body) at ht
    obtain ⟨j,capGuard,hj⟩ := ht
    have jB : j ≤ B := (scFin_limit ρ i j i.succ (.lit B) (Nat.succ_ne_self _)
      List.not_mem_nil List.not_mem_nil).mp capGuard
    have cs := (formulaRegisters_substitute_clean i j body).trans hc
    have ts := scCap_instantiate h ρ i j B hj
    obtain ⟨p,e,wp⟩ := ih _ (Nat.lt_succ_self (formulaNodes body)) _ (formulaNodes_substitute_clean i j body)
      (supported_substitute_clean h i j) cs ts
    refine ⟨.existsIntro i j body p,?_,scTrace_join jB wp⟩
    rw [infer_exists,e]
    exact if_pos (Eq.refl (substituteNFormula i j body))
  | @bounded i k b row hik hi hk hs =>
    obtain ⟨cb,cr⟩ := scClean_nil ((scClean_boundRegs row hik hi hk).symm.trans hc)
    let U := evalNumber ρ b
    have hb : closedValue b = some U := closedValue_of_registers_nil_clean ρ b cb
    have smaller : formulaNodes row < formulaNodes (boundedAt i k b row) := by
      have g := Nat.le_add_left (formulaNodes row + 1) (formulaNodes (.neg (lessAt k b (.ref i))))
      exact Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt g))
    have rows := (scFin_bound ρ i k b (scFin_cut B row) hik hi hk).mp ht
    have each (j : Nat) (hj : j < U+1) :
        ∃ p : TraceProof, infer p = some (substituteNFormula i j row) ∧ scTrace_weight p ≤ B := by
      have cs := (formulaRegisters_substitute_clean i j row).trans cr
      have sub := supported_substitute_clean hs i j
      have ok := scFin_eval_iff (scFin_cut_row hs B) (Function.update ρ i j)
      have yes := scFin_decided ok (rows j (Nat.le_of_lt_succ hj))
      exact ih _ smaller _ (formulaNodes_substitute_clean i j row) sub cs
        (scCap_instantiate hs ρ i j B yes)
    obtain ⟨children,len,check,weight⟩ := scCap_children i row 0 (U+1) B
      (fun j hj => by rw [Nat.zero_add]; exact each j hj)
    refine ⟨.bounded i k b row children,?_,weight⟩
    rw [infer_bounded,hb]
    change (if k ≠ i ∧ children.length = U+1 ∧ checkChildren i row 0 children = true
      then some (boundedAt i k b row) else none) = _
    exact if_pos ⟨hik,len,check⟩

theorem scCap_trace (ρ : Nat → Nat) (φ : NFormula) (hs : Supported φ)
    (hc : formulaRegisters φ = []) (B : Nat) (ht : numberFormula ρ (scFin_cut B φ)) :
    ∃ p : TraceProof, ConstructiveTraceChecker.infer p = some φ := by
  obtain ⟨p,hp,_⟩ := scCap_bounded ρ φ hs hc B ht
  exact ⟨p,hp⟩

#print axioms scCap_skip
#print axioms scCap_pass
#print axioms scCap_guard
#print axioms scCap_sub
#print axioms scCap_instantiate
#print axioms scCap_children
#print axioms scCap_bounded
#print axioms scCap_trace
end Concise.ConstructiveScope
