namespace Concise.ConstructiveScope
open Drk.Logicality.NativeArithmetic
open ConstructiveTreeChecker ConstructiveTraceChecker ConstructiveSoundness

set_option backward.match.sparseCases false in
/-- Retrieve the support facts needed by each recursive call directly
    from the inferred formula. No functionality of a parser is assumed. -/
def scTrace_parts : NFormula → Prop
  | .conj a b => Supported a ∧ Supported b
  | .disj a b => Supported a ∧ Supported b
  | .existsReg _ body => Supported body
  | .neg (.existsReg _ (.conj _ (.neg row))) => Supported row
  | _ => True

theorem scTrace_supported {φ : NFormula} (hs : Supported φ) : scTrace_parts φ := by
  cases hs with
  | equal _ _ => exact True.intro
  | notEqual _ _ => exact True.intro
  | notLess _ _ _ _ _ => exact True.intro
  | conj ha hb => exact And.intro ha hb
  | disj ha hb => exact And.intro ha hb
  | existsReg _ h => exact h
  | bounded _ _ _ _ _ _ h => exact h

theorem scTrace_apply (ρ : Nat → Nat) (i n B : Nat) {body : NFormula}
    (hs : Supported body) (t : numberFormula ρ (scFin_cut B (substituteNFormula i n body))) :
    numberFormula (Function.update ρ i n) (scFin_cut B body) := by
  rw [scCap_sub hs] at t
  exact (formula_substitution ρ i n (scFin_cut B body)).mp t

theorem scTrace_witness (ρ : Nat → Nat) (i n B : Nat) {body : NFormula}
    (hs : Supported body) (hn : n ≤ B)
    (t : numberFormula ρ (scFin_cut B (substituteNFormula i n body))) :
    numberFormula ρ (scFin_cut B (.existsReg i body)) :=
  ⟨n, (scFin_limit ρ i n i.succ (.lit B) (Nat.succ_ne_self i)
    List.not_mem_nil List.not_mem_nil).mpr hn, scTrace_apply ρ i n B hs t⟩

/-- A base proof can already encode existential witnesses. Their weights
    contribute to the same cap used by the outer bounded proof tree. -/
theorem scTrace_leaf (ρ : Nat → Nat) (B : Nat) (p : NProof) :
    ∀ φ, inferNProofConstructive p = some φ → Supported φ → scTrace_leafWeight p ≤ B →
      numberFormula ρ (scFin_cut B φ) := by
  induction p with
  | eq p =>
    intro φ h _ _
    have t := formula_sound (.eq p) φ h ρ
    obtain ⟨_,_,he⟩ := bind_some _ _ _ h
    cases Option.some.inj he
    exact t
  | neqClosed a b =>
    intro φ h _ _
    have t := formula_sound (.neqClosed a b) φ h ρ
    obtain ⟨_,he⟩ := if_some _ (NFormula.neg (.equal a b)) φ h
    cases he
    exact t
  | conj p q ihp ihq =>
    intro φ h hs le
    obtain ⟨a,hp,hr⟩ := bind_some _ _ _ h
    obtain ⟨b,hq,he⟩ := bind_some _ _ _ hr
    cases Option.some.inj he
    have parts : Supported a ∧ Supported b := scTrace_supported hs
    change Nat.max (scTrace_leafWeight p) (scTrace_leafWeight q) ≤ B at le
    exact ⟨ihp a hp parts.1 (scTrace_split le).1, ihq b hq parts.2 (scTrace_split le).2⟩
  | disjLeft p b ih =>
    intro φ h hs le
    obtain ⟨a,hp,he⟩ := bind_some _ _ _ h
    cases Option.some.inj he
    have parts : Supported a ∧ Supported b := scTrace_supported hs
    exact Or.inl (ih a hp parts.1 le)
  | disjRight a q ih =>
    intro φ h hs le
    obtain ⟨b,hq,he⟩ := bind_some _ _ _ h
    cases Option.some.inj he
    have parts : Supported a ∧ Supported b := scTrace_supported hs
    exact Or.inr (ih b hq parts.2 le)
  | existsIntro i n body p ih =>
    intro φ h hs le
    obtain ⟨ψ,hp,ht⟩ := bind_some _ _ _ h
    obtain ⟨eq,he⟩ := if_some _ (NFormula.existsReg i body) φ ht
    cases he
    have sub : Supported body := scTrace_supported hs
    change Nat.max n (scTrace_leafWeight p) ≤ B at le
    exact scTrace_witness ρ i n B sub (scTrace_split le).1
      (ih _ (hp.trans (congrArg some eq)) (supported_substitute_clean sub i n) (scTrace_split le).2)
  | allIntro i p ih =>
    intro φ h _ _
    have t := formula_sound (.allIntro i p) φ h ρ
    obtain ⟨_,_,he⟩ := bind_some _ _ _ h
    cases Option.some.inj he
    exact t

/-- Simultaneous induction on accepted trees and their child lists.
    Every child can use the common cap. The original bounded quantifier
    still ranges over its own closed bound, independently of the cap. -/
theorem scTrace_budget (p : TraceProof) : ∀ φ, infer p = some φ → Supported φ →
    ∀ ρ B, scTrace_weight p ≤ B → numberFormula ρ (scFin_cut B φ) := by
  refine TraceProof.rec
    (motive_1 := fun p => ∀ φ, infer p = some φ → Supported φ →
      ∀ ρ B, scTrace_weight p ≤ B → numberFormula ρ (scFin_cut B φ))
    (motive_2 := fun ps => ∀ i row start, checkChildren i row start ps = true →
      Supported row → ∀ ρ B, scTrace_weights ps ≤ B →
      ∀ j, j < ps.length →
        numberFormula (Function.update ρ i (start + j)) (scFin_cut B row))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ p
  · intro q φ h hs ρ B le
    exact scTrace_leaf ρ B q φ h hs le
  · intro k a b φ h _ ρ B _
    have t := trace_sound (.closedNotLess k a b) φ h ρ
    change (do
      let m ← closedValue a
      let n ← closedValue b
      if n ≤ m then some (NFormula.neg (lessAt k a b)) else none) = some φ at h
    obtain ⟨_,_,hr⟩ := bind_some _ _ _ h
    obtain ⟨_,_,ht⟩ := bind_some _ _ _ hr
    obtain ⟨_,he⟩ := if_some _ (NFormula.neg (lessAt k a b)) φ ht
    cases he
    exact t
  · intro p q ihp ihq φ h hs ρ B le
    obtain ⟨a,hp,hr⟩ := bind_some _ _ _ h
    obtain ⟨b,hq,he⟩ := bind_some _ _ _ hr
    cases Option.some.inj he
    have parts : Supported a ∧ Supported b := scTrace_supported hs
    change Nat.max (scTrace_weight p) (scTrace_weight q) ≤ B at le
    exact ⟨ihp a hp parts.1 ρ B (scTrace_split le).1, ihq b hq parts.2 ρ B (scTrace_split le).2⟩
  · intro p b ih φ h hs ρ B le
    obtain ⟨a,hp,he⟩ := bind_some _ _ _ h
    cases Option.some.inj he
    have parts : Supported a ∧ Supported b := scTrace_supported hs
    exact Or.inl (ih a hp parts.1 ρ B le)
  · intro a q ih φ h hs ρ B le
    obtain ⟨b,hq,he⟩ := bind_some _ _ _ h
    cases Option.some.inj he
    have parts : Supported a ∧ Supported b := scTrace_supported hs
    exact Or.inr (ih b hq parts.2 ρ B le)
  · intro i n body q ih φ h hs ρ B le
    obtain ⟨ψ,hq,ht⟩ := bind_some _ _ _ h
    obtain ⟨eq,he⟩ := if_some _ (NFormula.existsReg i body) φ ht
    cases he
    have sub : Supported body := scTrace_supported hs
    change Nat.max n (scTrace_weight q) ≤ B at le
    exact scTrace_witness ρ i n B sub (scTrace_split le).1
      (ih _ (hq.trans (congrArg some eq)) (supported_substitute_clean sub i n) ρ B (scTrace_split le).2)
  · intro i k b row ps ih φ h hs ρ B le
    obtain ⟨m,hb,ht⟩ := bind_some _ _ _ h
    obtain ⟨hc,he⟩ := if_some _ (boundedAt i k b row) φ ht
    cases he
    have hr : Supported row := scTrace_supported hs
    change numberFormula ρ (boundedAt i k b (scFin_cut B row))
    rintro ⟨j,g,deny⟩
    have hjm : j ≤ m := Nat.le_of_not_gt (fun lt =>
      g (bounded_order_intro ρ i k b m j hb hc.1 lt))
    have len : j < ps.length := hc.2.1.symm ▸ Nat.lt_succ_of_le hjm
    exact deny ((Nat.zero_add j) ▸ ih i row 0 hc.2.2 hr ρ B le j len)
  · intro i row start _ _ ρ B _ j hj
    exact False.elim (Nat.not_lt_zero j hj)
  · intro p ps ihp ihps i row start ok hs ρ B le j hj
    have good := and_true _ _ ok
    have hit : infer p = some (substituteNFormula i start row) := of_decide_eq_true good.1
    change Nat.max (scTrace_weight p) (scTrace_weights ps) ≤ B at le
    cases j with
    | zero =>
      exact scTrace_apply ρ i start B hs (ihp _ hit (supported_substitute_clean hs i start)
        ρ B (scTrace_split le).1)
    | succ j =>
      have e : (start + 1) + j = start + (j + 1) :=
        (Nat.add_assoc start 1 j).trans (congrArg (Nat.add start) (Nat.add_comm 1 j))
      exact e ▸ ihps i row (start+1) good.2 hs ρ B (scTrace_split le).2 j
        (Nat.lt_of_succ_lt_succ hj)

/-- For closed supported formulas the accepted tree supplies a numerical
    bound directly. In fact scTrace_budget also covers open formulas. -/
theorem scTrace_cap (ρ : Nat → Nat) (φ : NFormula) (hs : Supported φ)
    (_hc : formulaRegisters φ = []) (p : TraceProof) (hp : infer p = some φ) :
    ∃ k, ∀ B, k ≤ B → numberFormula ρ (scFin_cut B φ) :=
  ⟨scTrace_weight p, scTrace_budget p φ hp hs ρ⟩

#print axioms scTrace_parts
#print axioms scTrace_supported
#print axioms scTrace_apply
#print axioms scTrace_witness
#print axioms scTrace_leaf
#print axioms scTrace_budget
#print axioms scTrace_cap
end Concise.ConstructiveScope
