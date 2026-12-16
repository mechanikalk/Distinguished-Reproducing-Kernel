namespace Concise.ConstructiveScope
open Drk.Logicality.NativeArithmetic
open ConstructiveTraceChecker ConstructiveSoundness

/-- Stage B restricts existential witnesses inside the formula.
    It places no bound on proof encodings, heights or bounded universals. -/
def scThreshold (ρ : Nat → Nat) (φ : NFormula) (B : Nat) : Bool :=
  scFin_eval ρ (scFin_cut B φ)

def scThreshold_hit (φ : NFormula) := ∃ B, scThreshold (fun _ => 0) φ B = true

theorem scThreshold_bounded (ρ : Nat → Nat) (φ : NFormula) (hs : Supported φ)
    (hc : formulaRegisters φ = []) (B : Nat) :
    scThreshold ρ φ B = true ↔
      ∃ p : TraceProof, infer p = some φ ∧ scTrace_weight p ≤ B := by
  have e := scFin_eval_iff (scFin_cut_row hs B) ρ
  constructor
  · exact fun hit => scCap_bounded ρ φ hs hc B (e.mp hit)
  rintro ⟨p,h,le⟩
  exact e.mpr (scTrace_budget p φ h hs ρ B le)

theorem scThreshold_grows (ρ : Nat → Nat) (φ : NFormula) (hs : Supported φ)
    {B C : Nat} (le : B ≤ C) :
    scThreshold ρ φ B = true → scThreshold ρ φ C = true := by
  intro hit
  exact (scFin_eval_iff (scFin_cut_row hs C) ρ).mpr
    (scFin_cut_mono hs le ρ ((scFin_eval_iff (scFin_cut_row hs B) ρ).mp hit))

/-- A closed formula has the same finite tests under every register assignment. -/
theorem scThreshold_fixed (ρ σ : Nat → Nat) (φ : NFormula) (hs : Supported φ)
    (hc : formulaRegisters φ = []) (B : Nat) :
    scThreshold ρ φ B = true ↔ scThreshold σ φ B = true :=
  (scThreshold_bounded ρ φ hs hc B).trans (scThreshold_bounded σ φ hs hc B).symm

theorem scThreshold_trace (φ : NFormula) (hs : Supported φ) (hc : formulaRegisters φ = []) :
    scThreshold_hit φ ↔ ∃ p : TraceProof, infer p = some φ := by
  constructor
  · rintro ⟨B,t⟩
    obtain ⟨p,h,_⟩ := (scThreshold_bounded (fun _ => 0) φ hs hc B).mp t
    exact ⟨p,h⟩
  rintro ⟨p,h⟩
  exact ⟨scTrace_weight p,(scThreshold_bounded (fun _ => 0) φ hs hc _).mpr
    ⟨p,h,Nat.le_refl _⟩⟩

/-- At the first successful stage a trace with exactly that witness budget
    exists. The scan stops by a supplied finite success. -/
theorem scThreshold_best (φ : NFormula) (hs : Supported φ) (hc : formulaRegisters φ = [])
    (hit : scThreshold_hit φ) :
    ∃ p : TraceProof, infer p = some φ ∧
      (∀ ρ B, scThreshold ρ φ B = true ↔ scTrace_weight p ≤ B) ∧
      (∀ q, infer q = some φ → scTrace_weight p ≤ scTrace_weight q) := by
  let zero : Nat → Nat := fun _ => 0
  obtain ⟨n,t⟩ := hit
  let k := scTurn (scThreshold zero φ) n
  have first : scLeast (scThreshold zero φ) k := scTurn_hit t
  have least := first.2
  obtain ⟨p,hp,pk⟩ := (scThreshold_bounded zero φ hs hc k).mp first.1
  have min : ∀ q, infer q = some φ → scTrace_weight p ≤ scTrace_weight q :=
    fun q hq => Nat.le_trans pk (least _ ((scThreshold_bounded zero φ hs hc _).mpr
      ⟨q,hq,Nat.le_refl _⟩))
  refine ⟨p,hp,?_,min⟩
  intro ρ B
  constructor
  · intro h
    obtain ⟨q,hq,qb⟩ := (scThreshold_bounded ρ φ hs hc B).mp h
    exact Nat.le_trans (min q hq) qb
  exact fun le => (scThreshold_bounded ρ φ hs hc B).mpr ⟨p,hp,le⟩

theorem scThreshold_possible (φ : NFormula) (hs : Supported φ) (hc : formulaRegisters φ = [])
    (ρ : Nat → Nat) (ht : numberFormula ρ φ) : ¬ ¬ scThreshold_hit φ :=
  fun no => scClean_weak φ hs hc ρ ht (fun p => no ((scThreshold_trace φ hs hc).mpr p))

/-- The extraction rule is a proposition whose status is being tested. -/
def scThreshold_rule : Prop :=
  ∀ φ, Supported φ → formulaRegisters φ = [] → (¬ ¬ scThreshold_hit φ) → scThreshold_hit φ

theorem scThreshold_exact : scOne_derivation ↔ scThreshold_rule := by
  constructor
  · intro solve φ hs hc nn
    let zero : Nat → Nat := fun _ => 0
    have stable := (scClean_derivation_iff zero).mp (fun ψ s c => solve ψ s c zero)
    have t : numberFormula zero φ := by
      apply stable φ hs hc
      intro deny
      apply nn
      intro witness
      obtain ⟨p,h⟩ := (scThreshold_trace φ hs hc).mp witness
      exact deny (trace_sound p φ h zero)
    exact (scThreshold_trace φ hs hc).mpr (solve φ hs hc zero t)
  intro step φ hs hc ρ ht
  exact (scThreshold_trace φ hs hc).mp (step φ hs hc (scThreshold_possible φ hs hc ρ ht))

theorem scThreshold_complete : scOne_complete ↔ scThreshold_rule :=
  scOne_agree.symm.trans scThreshold_exact

/-- Fixed indices are precisely the minimum witness budgets of accepted
    proofs. The minimum is unique even when the proof is not. -/
theorem scThreshold_point (φ : NFormula) (hs : Supported φ) (hc : formulaRegisters φ = [])
    (n : Nat) :
    scTurn (scThreshold (fun _ => 0) φ) n = n ↔
      ∃ p : TraceProof, infer p = some φ ∧ scTrace_weight p = n ∧
        ∀ q, infer q = some φ → n ≤ scTrace_weight q := by
  let zero : Nat → Nat := fun _ => 0
  apply (scTurn_fixed _ _).trans
  constructor
  · intro first
    obtain ⟨p,ok,le⟩ := (scThreshold_bounded zero φ hs hc n).mp first.1
    have min : ∀ q, infer q = some φ → n ≤ scTrace_weight q := fun q h =>
      first.2 _ ((scThreshold_bounded zero φ hs hc _).mpr ⟨q,h,Nat.le_refl _⟩)
    exact ⟨p,ok,Nat.le_antisymm le (min p ok),min⟩
  rintro ⟨p,ok,eq,min⟩
  refine ⟨(scThreshold_bounded zero φ hs hc n).mpr ⟨p,ok,Nat.le_of_eq eq⟩,?_⟩
  intro j t
  obtain ⟨q,h,le⟩ := (scThreshold_bounded zero φ hs hc j).mp t
  exact Nat.le_trans (min q h) le

/-- A finite crossing supplies the index by computation. The iteration
    bound is independent of the starting point and of the proof chosen. -/
theorem scThreshold_attractor (φ : NFormula) (hs : Supported φ) (hc : formulaRegisters φ = [])
    (j : Nat) (yes : scThreshold (fun _ => 0) φ j = true) :
    let b := scThreshold (fun _ => 0) φ
    let m := scTurn b j
    m ≤ j ∧ (∃ p : TraceProof, infer p = some φ ∧ scTrace_weight p = m) ∧
    (∀ n, scTurn b n = n ↔ n = m) ∧ ∀ x, scIter b x m.succ = m := by
  let b := scThreshold (fun _ => 0) φ
  let m := scTurn b j
  have least : scLeast b m := scTurn_hit yes
  have fixed := (scTurn_fixed b m).mpr least
  obtain ⟨p,ok,eq,_⟩ := (scThreshold_point φ hs hc m).mp fixed
  refine ⟨least.2 j yes,⟨p,ok,eq⟩,?_,scTurn_converges least⟩
  intro n
  exact ⟨fun f => scLeast_unique ((scTurn_fixed b n).mp f) least,
    fun e => (congrArg (scTurn b) e).trans (fixed.trans e.symm)⟩

/-- Excluding endless advance and exhibiting a fixed index are the two
    sides of the remaining witness extraction question. -/
theorem scThreshold_motion : scOne_complete ↔
    ∀ φ, Supported φ → formulaRegisters φ = [] →
      (¬ ∀ n, scTurn (scThreshold (fun _ => 0) φ) n = n.succ) →
        ∃ n, scTurn (scThreshold (fun _ => 0) φ) n = n := by
  apply scThreshold_complete.trans
  constructor
  · intro solve φ hs hc no
    let b := scThreshold (fun _ => 0) φ
    obtain ⟨j,t⟩ := solve φ hs hc (fun none => no ((scTurn_none b).mp none))
    exact ⟨scTurn b j,(scTurn_fixed b _).mpr (scTurn_hit t)⟩
  intro find φ hs hc nn
  let b := scThreshold (fun _ => 0) φ
  obtain ⟨n,f⟩ := find φ hs hc (fun moving => nn ((scTurn_none b).mpr moving))
  exact ⟨n,((scTurn_fixed b n).mp f).1⟩

end Concise.ConstructiveScope
