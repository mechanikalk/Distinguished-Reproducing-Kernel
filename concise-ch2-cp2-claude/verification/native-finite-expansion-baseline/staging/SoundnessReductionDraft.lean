import Concise.ConstructiveCodeChecker

/-! Direct full-language numeric soundness. Option and conditional inversion
uses constructors rather than proposition-equality simplification or function
extensionality. The native syntax, operations, checker and interpretation are
unchanged. This is a proof-dependency reduction, not a construction of Nat,
a geometric model, encoded round trips or internal universal completeness. -/
namespace Concise.SoundnessReductionDraft
open Drk.Logicality.NativeArithmetic Concise.ConstructiveTreeChecker

theorem bind_some {α β : Type} (x : Option α) (f : α → Option β) (b : β)
    (h : x.bind f = some b) : ∃ a, x = some a ∧ f a = some b := by
  cases x with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

theorem if_some {α : Type} (P : Prop) [d : Decidable P] (a b : α)
    (h : (if P then some a else none) = some b) : P ∧ a = b := by
  cases d with
  | isFalse hn => cases h
  | isTrue hp => exact ⟨hp, Option.some.inj h⟩

theorem and_true (a b : Bool) (h : (a && b) = true) : a = true ∧ b = true := by
  cases a with
  | false => cases h
  | true =>
    cases b with
    | false => cases h
    | true => exact ⟨rfl, rfl⟩

theorem checked_pair {test : Nat → Nat → Bool} {x y : Option Nat}
    (h : OptionLeafCore.checkPair test x y = true) :
    ∃ m n, x = some m ∧ y = some n ∧ test m n = true := by
  cases x with
  | none => cases h
  | some m =>
    cases y with
    | none => cases h
    | some n => exact ⟨m, n, rfl, rfl, h⟩

theorem eval_closed (ρ : Nat → Nat) (a : ATerm) (n : Nat)
    (h : closedValue a = some n) : evalNumber ρ a = n := by
  induction a generalizing n with
  | lit m => exact Option.some.inj h
  | ref i => cases h
  | plus a b ha hb =>
    obtain ⟨m, hm, hrest⟩ := bind_some _ _ _ h
    obtain ⟨k, hk, hout⟩ := bind_some _ _ _ hrest
    exact (congrArg₂ Nat.add (ha m hm) (hb k hk)).trans (Option.some.inj hout)
  | times a b ha hb =>
    obtain ⟨m, hm, hrest⟩ := bind_some _ _ _ h
    obtain ⟨k, hk, hout⟩ := bind_some _ _ _ hrest
    exact (congrArg₂ Nat.mul (ha m hm) (hb k hk)).trans (Option.some.inj hout)

theorem eval_substitution (ρ : Nat → Nat) (i : Nat) (a b : ATerm) :
    evalNumber ρ (substituteA i a b) = evalNumber (Function.update ρ i (evalNumber ρ a)) b := by
  induction b with
  | lit n => rfl
  | ref j =>
    by_cases h : j = i
    · subst j
      change evalNumber ρ (if i = i then a else ATerm.ref i) = _
      rw [if_pos rfl]
      exact (Function.update_self i (evalNumber ρ a) ρ).symm
    · change evalNumber ρ (if j = i then a else ATerm.ref j) = _
      rw [if_neg h]
      exact (Function.update_of_ne h (evalNumber ρ a) ρ).symm
  | plus b c hb hc => exact congrArg₂ Nat.add hb hc
  | times b c hb hc => exact congrArg₂ Nat.mul hb hc

theorem accepted_iff_infer (p : TraceProof) (φ : NFormula) :
    ConstructiveTraceChecker.check p φ = true ↔ ConstructiveTraceChecker.infer p = some φ :=
  ⟨of_decide_eq_true, fun h => decide_eq_true h⟩

theorem arithmetic_sound (p : AProof) (e : Equation)
    (h : inferAProofConstructive p = some e) (ρ : Nat → Nat) :
    evalNumber ρ e.1 = evalNumber ρ e.2 := by
  induction p generalizing e ρ with
  | refl a => cases Option.some.inj h; rfl
  | closed f =>
    obtain ⟨hc, he⟩ := if_some _ f e h
    cases he
    obtain ⟨m, n, hm, hn, hmn⟩ := checked_pair hc
    exact (eval_closed ρ _ m hm).trans
      ((of_decide_eq_true hmn).trans (eval_closed ρ _ n hn).symm)
  | symm p ih =>
    obtain ⟨f, hp, he⟩ := bind_some _ _ _ h
    cases Option.some.inj he
    exact (ih f hp ρ).symm
  | trans p q ihp ihq =>
    obtain ⟨f, hp, hr⟩ := bind_some _ _ _ h
    obtain ⟨g, hq, ht⟩ := bind_some _ _ _ hr
    obtain ⟨hm, he⟩ := if_some _ (f.1, g.2) e ht
    cases he
    exact (ihp f hp ρ).trans ((congrArg (evalNumber ρ) hm).trans (ihq g hq ρ))
  | plus p q ihp ihq =>
    obtain ⟨f, hp, hr⟩ := bind_some _ _ _ h
    obtain ⟨g, hq, he⟩ := bind_some _ _ _ hr
    cases Option.some.inj he
    exact congrArg₂ Nat.add (ihp f hp ρ) (ihq g hq ρ)
  | times p q ihp ihq =>
    obtain ⟨f, hp, hr⟩ := bind_some _ _ _ h
    obtain ⟨g, hq, he⟩ := bind_some _ _ _ hr
    cases Option.some.inj he
    exact congrArg₂ Nat.mul (ihp f hp ρ) (ihq g hq ρ)
  | inst i a p ih =>
    obtain ⟨f, hp, he⟩ := bind_some _ _ _ h
    cases Option.some.inj he
    exact (eval_substitution ρ i a f.1).trans
      ((ih f hp _).trans (eval_substitution ρ i a f.2).symm)
  | addComm a b => cases Option.some.inj h; exact Nat.add_comm _ _

theorem eval_congr (ρ σ : Nat → Nat) (h : ∀ i, ρ i = σ i) (a : ATerm) :
    evalNumber ρ a = evalNumber σ a := by
  induction a with
  | lit n => rfl
  | ref i => exact h i
  | plus a b ha hb => exact congrArg₂ Nat.add ha hb
  | times a b ha hb => exact congrArg₂ Nat.mul ha hb

theorem formula_congr (ρ σ : Nat → Nat) (h : ∀ i, ρ i = σ i) (φ : NFormula) :
    numberFormula ρ φ ↔ numberFormula σ φ := by
  induction φ generalizing ρ σ with
  | equal a b =>
    exact ⟨fun he => (eval_congr ρ σ h a).symm.trans (he.trans (eval_congr ρ σ h b)),
      fun he => (eval_congr ρ σ h a).trans (he.trans (eval_congr ρ σ h b).symm)⟩
  | conj a b ha hb => exact and_congr (ha ρ σ h) (hb ρ σ h)
  | disj a b ha hb => exact or_congr (ha ρ σ h) (hb ρ σ h)
  | neg a ha => exact not_congr (ha ρ σ h)
  | existsReg i body ih =>
    apply exists_congr
    intro n
    apply ih
    intro j
    by_cases hj : j = i
    · subst j
      rw [Function.update_self, Function.update_self]
    · exact (Function.update_of_ne hj n ρ).trans
        ((h j).trans (Function.update_of_ne hj n σ).symm)

theorem formula_substitution (ρ : Nat → Nat) (i n : Nat) (φ : NFormula) :
    numberFormula ρ (substituteNFormula i n φ) ↔ numberFormula (Function.update ρ i n) φ := by
  induction φ generalizing ρ with
  | equal a b =>
    exact ⟨fun he => (eval_substitution ρ i (.lit n) a).symm.trans
      (he.trans (eval_substitution ρ i (.lit n) b)),
      fun he => (eval_substitution ρ i (.lit n) a).trans
        (he.trans (eval_substitution ρ i (.lit n) b).symm)⟩
  | conj a b ha hb => exact and_congr (ha ρ) (hb ρ)
  | disj a b ha hb => exact or_congr (ha ρ) (hb ρ)
  | neg a ha => exact not_congr (ha ρ)
  | existsReg j body ih =>
    by_cases hji : j = i
    · subst j
      change numberFormula ρ (if i = i then .existsReg i body else
        .existsReg i (substituteNFormula i n body)) ↔ _
      rw [if_pos rfl]
      apply exists_congr
      intro m
      apply formula_congr
      intro k
      by_cases hk : k = i
      · subst k
        rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hk, Function.update_of_ne hk, Function.update_of_ne hk]
    · change numberFormula ρ (if j = i then .existsReg j body else
        .existsReg j (substituteNFormula i n body)) ↔ _
      rw [if_neg hji]
      apply exists_congr
      intro m
      refine (ih _).trans (formula_congr _ _ ?_ body)
      intro k
      by_cases hki : k = i
      · subst k
        rw [Function.update_self, Function.update_of_ne (Ne.symm hji), Function.update_self]
      · by_cases hkj : k = j
        · subst k
          rw [Function.update_of_ne hji, Function.update_self, Function.update_self]
        · rw [Function.update_of_ne hki, Function.update_of_ne hkj,
            Function.update_of_ne hkj, Function.update_of_ne hki]

theorem formula_sound (p : NProof) (φ : NFormula)
    (h : inferNProofConstructive p = some φ) (ρ : Nat → Nat) : numberFormula ρ φ := by
  induction p generalizing φ ρ with
  | eq p =>
    obtain ⟨e, hp, he⟩ := bind_some _ _ _ h
    cases Option.some.inj he
    exact arithmetic_sound p e hp ρ
  | neqClosed a b =>
    obtain ⟨hc, he⟩ := if_some _ (NFormula.neg (.equal a b)) φ h
    cases he
    obtain ⟨m, n, hm, hn, hmn⟩ := checked_pair hc
    intro heq
    exact (of_decide_eq_true hmn) ((eval_closed ρ a m hm).symm.trans
      (heq.trans (eval_closed ρ b n hn)))
  | conj p q ihp ihq =>
    obtain ⟨ψ, hp, hr⟩ := bind_some _ _ _ h
    obtain ⟨χ, hq, he⟩ := bind_some _ _ _ hr
    cases Option.some.inj he
    exact ⟨ihp ψ hp ρ, ihq χ hq ρ⟩
  | disjLeft p ψ ih =>
    obtain ⟨χ, hp, he⟩ := bind_some _ _ _ h
    cases Option.some.inj he
    exact Or.inl (ih χ hp ρ)
  | disjRight ψ p ih =>
    obtain ⟨χ, hp, he⟩ := bind_some _ _ _ h
    cases Option.some.inj he
    exact Or.inr (ih χ hp ρ)
  | existsIntro i n body p ih =>
    obtain ⟨ψ, hp, ht⟩ := bind_some _ _ _ h
    obtain ⟨hs, he⟩ := if_some _ (NFormula.existsReg i body) φ ht
    cases he
    exact ⟨n, (formula_substitution ρ i n body).1 (hs ▸ ih ψ hp ρ)⟩
  | allIntro i p ih =>
    obtain ⟨ψ, hp, he⟩ := bind_some _ _ _ h
    cases Option.some.inj he
    rintro ⟨n, hn⟩
    exact hn (ih ψ hp (Function.update ρ i n))

theorem less_closed_elim (ρ : Nat → Nat) (k : Nat) (a b : ATerm) (m n : Nat)
    (ha : closedValue a = some m) (hb : closedValue b = some n)
    (h : numberFormula ρ (lessAt k a b)) : m < n := by
  obtain ⟨v, hv⟩ := h
  have he : m + v + 1 = n :=
    (congrArg (fun x => x + 1) (congrArg₂ Nat.add
      (eval_closed (Function.update ρ k v) a m ha) (Function.update_self k v ρ))).symm.trans
        (hv.trans (eval_closed (Function.update ρ k v) b n hb))
  exact he ▸ Nat.lt_succ_of_le (Nat.le_add_right m v)

theorem le_add_witness {m n : Nat} (h : m ≤ n) : ∃ k, n = m + k := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step h ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, congrArg Nat.succ hk⟩

theorem bounded_order_intro (ρ : Nat → Nat) (i k : Nat) (bound : ATerm)
    (B j : Nat) (hb : closedValue bound = some B) (hk : k ≠ i) (hj : B < j) :
    numberFormula (Function.update ρ i j) (lessAt k bound (.ref i)) := by
  obtain ⟨v, hv⟩ := le_add_witness hj
  refine ⟨v, ?_⟩
  have hi := (Function.update_of_ne (Ne.symm hk) v (Function.update ρ i j)).trans
    (Function.update_self i j ρ)
  exact (congrArg (fun x => x + 1) (congrArg₂ Nat.add
      (eval_closed (Function.update (Function.update ρ i j) k v) bound B hb)
      (Function.update_self k v (Function.update ρ i j)))).trans
    ((Nat.add_right_comm B v 1).trans (hv.symm.trans hi.symm))

/-- The unchanged nested proof/list recursor covers every bounded child. -/
theorem trace_sound (p : TraceProof) : ∀ φ,
    ConstructiveTraceChecker.infer p = some φ → ∀ ρ, numberFormula ρ φ := by
  refine TraceProof.rec
    (motive_1 := fun p => ∀ φ, ConstructiveTraceChecker.infer p = some φ →
      ∀ ρ, numberFormula ρ φ)
    (motive_2 := fun ps => ∀ i row start,
      ConstructiveTraceChecker.checkChildren i row start ps = true →
      ∀ ρ j, j < ps.length → numberFormula ρ (substituteNFormula i (start + j) row))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ p
  · intro q φ h ρ
    exact formula_sound q φ h ρ
  · intro k a b φ h ρ
    change (do
      let m ← closedValue a
      let n ← closedValue b
      if n ≤ m then some (NFormula.neg (lessAt k a b)) else none) = some φ at h
    obtain ⟨m, hm, hr⟩ := bind_some _ _ _ h
    obtain ⟨n, hn, ht⟩ := bind_some _ _ _ hr
    obtain ⟨hle, he⟩ := if_some _ (NFormula.neg (lessAt k a b)) φ ht
    cases he
    exact fun hless => (Nat.not_lt_of_ge hle) (less_closed_elim ρ k a b m n hm hn hless)
  · intro q r ihq ihr φ h ρ
    obtain ⟨ψ, hq, hr⟩ := bind_some _ _ _ h
    obtain ⟨χ, hqr, he⟩ := bind_some _ _ _ hr
    cases Option.some.inj he
    exact ⟨ihq ψ hq ρ, ihr χ hqr ρ⟩
  · intro q ψ ih φ h ρ
    obtain ⟨χ, hq, he⟩ := bind_some _ _ _ h
    cases Option.some.inj he
    exact Or.inl (ih χ hq ρ)
  · intro ψ q ih φ h ρ
    obtain ⟨χ, hq, he⟩ := bind_some _ _ _ h
    cases Option.some.inj he
    exact Or.inr (ih χ hq ρ)
  · intro i n body q ih φ h ρ
    obtain ⟨ψ, hq, ht⟩ := bind_some _ _ _ h
    obtain ⟨hs, he⟩ := if_some _ (NFormula.existsReg i body) φ ht
    cases he
    exact ⟨n, (formula_substitution ρ i n body).1 (hs ▸ ih ψ hq ρ)⟩
  · intro i k bound row ps ih φ h ρ
    obtain ⟨B, hb, ht⟩ := bind_some _ _ _ h
    obtain ⟨hc, he⟩ := if_some _ (boundedAt i k bound row) φ ht
    cases he
    rintro ⟨j, hj, hrow⟩
    have hjB : j ≤ B := Nat.le_of_not_gt (fun hBj =>
      hj (bounded_order_intro ρ i k bound B j hb hc.1 hBj))
    have hjlen : j < ps.length := hc.2.1.symm ▸ Nat.lt_succ_of_le hjB
    exact hrow ((formula_substitution ρ i j row).1
      ((Nat.zero_add j) ▸ ih i row 0 hc.2.2 ρ j hjlen))
  · intro i row start h ρ j hj
    exact False.elim (Nat.not_lt_zero j hj)
  · intro q qs ihq ihqs i row start h ρ j hj
    have hh := and_true _ _ h
    have hq : ConstructiveTraceChecker.infer q = some (substituteNFormula i start row) :=
      of_decide_eq_true hh.1
    cases j with
    | zero => exact ihq _ hq ρ
    | succ j =>
      have hj' : j < qs.length := Nat.lt_of_succ_lt_succ hj
      have hindex : (start + 1) + j = start + (j + 1) :=
        (Nat.add_assoc start 1 j).trans (congrArg (Nat.add start) (Nat.add_comm 1 j))
      exact hindex ▸ ihqs i row (start + 1) hh.2 ρ j hj'

theorem check_sound (p : TraceProof) (φ : NFormula)
    (h : ConstructiveTraceChecker.check p φ = true) (ρ : Nat → Nat) : numberFormula ρ φ :=
  trace_sound p φ ((accepted_iff_infer p φ).1 h) ρ

theorem raw_sound (proofCode formulaCode : Nat) (φ : NFormula)
    (hdecode : ConstructiveCodecs.decodeNFormula formulaCode = some φ)
    (hcheck : ConstructiveCodecs.checkTraceProofCode proofCode formulaCode = true)
    (ρ : Nat → Nat) : numberFormula ρ φ := by
  unfold ConstructiveCodecs.checkTraceProofCode at hcheck
  cases hp : ConstructiveCodecs.decodeTraceProof proofCode with
  | none => rw [hp] at hcheck; cases hcheck
  | some p =>
    rw [hp, hdecode] at hcheck
    exact check_sound p φ hcheck ρ

theorem raw_acceptance_sound (proofCode formulaCode : Nat)
    (hcheck : ConstructiveCodecs.checkTraceProofCode proofCode formulaCode = true) :
    ∃ φ, ConstructiveCodecs.decodeNFormula formulaCode = some φ ∧
      ∀ ρ, numberFormula ρ φ := by
  cases hp : ConstructiveCodecs.decodeTraceProof proofCode with
  | none =>
    unfold ConstructiveCodecs.checkTraceProofCode at hcheck
    rw [hp] at hcheck
    cases hcheck
  | some p =>
    cases hf : ConstructiveCodecs.decodeNFormula formulaCode with
    | none =>
      unfold ConstructiveCodecs.checkTraceProofCode at hcheck
      rw [hp, hf] at hcheck
      cases hcheck
    | some φ => exact ⟨φ, rfl, raw_sound proofCode formulaCode φ hf hcheck⟩

end Concise.SoundnessReductionDraft
