import RowFixed
import SearchExtremes

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Drk.Logicality.NativeArithmetic
open Concise.ConstructiveScope

variable {X : Type} {Q R M D P : X → X → Prop}
variable {e o f x y z : X} {K L : X → X → X → Prop}

open Concise.ConstructiveTraceChecker (infer)

/- Evaluate bounded universals by checking the row at every generated
    input through the term value. This evaluation uses only the relations
    on the face. The predicate allow restricts existential witnesses only.
    We use it only at supported syntax, where the displayed pattern is
    exactly the bounded universal constructor. -/
set_option backward.match.sparseCases false in
def sr_eval (R : X → X → Prop) (e o : X) (allow : X → Prop) (σ : Nat → X → Prop) : NFormula → Prop
  | .equal a b => sr_formula R e o σ (.equal a b)
  | .conj a b => sr_eval R e o allow σ a ∧ sr_eval R e o allow σ b
  | .disj a b => sr_eval R e o allow σ a ∨ sr_eval R e o allow σ b
  | .existsReg i a => ∃ x, rc_count R e o x ∧ allow x ∧
      sr_eval R e o allow (Function.update σ i (fun y => SameRow R y x)) a
  | .neg (.existsReg i (.conj
      (.neg (.existsReg _ (.equal (.plus (.plus bound _) _) _))) (.neg row))) =>
    ∀ x y, rc_count R e o x → sr_term R e o σ bound y → sr_below R e o x y →
      sr_eval R e o allow (Function.update σ i (fun u => SameRow R u x)) row
  | .neg a => sr_formula R e o σ (.neg a)
termination_by structural φ => φ

def sr_positive (R : X → X → Prop) (e o : X) (σ : Nat → X → Prop) (φ : NFormula) :=
  sr_eval R e o (fun _ => True) σ φ

/-- The same evaluation at a specified count. No numerical value is
    assigned to that count by this definition. -/
def sr_limited (R : X → X → Prop) (e o : X) (φ : NFormula) (x : X) :=
  sr_eval R e o (fun u => sr_below R e o u x) (fun _ _ => False) φ

def sr_budget (cap : Option Nat) (ρ : Nat → Nat) (φ : NFormula) :=
  match cap with
  | none => scReal ρ φ
  | some B => numberFormula ρ (scFin_cut B φ)

/-- Open expressions, with or without a specified upper bound, have
    the same interpretation on every agreeing presentation. -/
theorem sr_eval_meaning (w : rw_marked Q e o f M D P) (d : sr_agree R Q)
    {allow : X → Prop} {cap : Option Nat}
    (limit : ∀ n x, rnum_at Q e o n x → (allow x ↔ ∀ B, cap = some B → n ≤ B))
    {φ : NFormula} (hs : Supported φ) {σ : Nat → X → Prop} {ρ : Nat → Nat}
    (env : sr_environment Q e o σ ρ (formulaRegisters φ)) :
    sr_eval R e o allow σ φ ↔ sr_budget cap ρ φ := by
  induction hs generalizing σ ρ with
  | equal a b =>
    apply (sr_meaning w d _ env).trans
    cases cap with
    | none => exact (scReal_finite ρ (.equal a b)).symm
    | some _ => exact Iff.rfl
  | notEqual a b =>
    apply (sr_meaning w d _ env).trans
    cases cap with
    | none => exact (scReal_finite ρ (.notEqual a b)).symm
    | some _ => exact Iff.rfl
  | notLess k a b ha hb =>
    apply (sr_meaning w d _ env).trans
    cases cap with
    | none => exact (scReal_finite ρ (.notLess k a b ha hb)).symm
    | some _ => exact Iff.rfl
  | @conj a b sa sb ha hb =>
    obtain ⟨ea,eb⟩ := sr_split (a := formulaRegisters a) (b := formulaRegisters b) env
    have join : sr_budget cap ρ (.conj a b) ↔ sr_budget cap ρ a ∧ sr_budget cap ρ b := by
      cases cap with
      | none => exact scReal_conj ρ sa sb
      | some _ => exact Iff.rfl
    apply Iff.trans _ join.symm
    exact ⟨fun h => ⟨(ha ea).mp h.1,(hb eb).mp h.2⟩,
      fun h => ⟨(ha ea).mpr h.1,(hb eb).mpr h.2⟩⟩
  | @disj a b sa sb ha hb =>
    obtain ⟨ea,eb⟩ := sr_split (a := formulaRegisters a) (b := formulaRegisters b) env
    have join : sr_budget cap ρ (.disj a b) ↔ sr_budget cap ρ a ∨ sr_budget cap ρ b := by
      cases cap with
      | none => exact scReal_disj ρ sa sb
      | some _ => exact Iff.rfl
    apply Iff.trans _ join.symm
    exact ⟨Or.imp (ha ea).mp (hb eb).mp,Or.imp (ha ea).mpr (hb eb).mpr⟩
  | @existsReg i body ok ih =>
    have one : sr_budget cap ρ (.existsReg i body) ↔
        ∃ n, (∀ B, cap = some B → n ≤ B) ∧ sr_budget cap (Function.update ρ i n) body := by
      cases cap with
      | none =>
        apply (scReal_exists ρ i ok).trans
        exact ⟨fun ⟨n,t⟩ => ⟨n,(fun _ eq => nomatch eq),t⟩,fun ⟨n,_,t⟩ => ⟨n,t⟩⟩
      | some B =>
        have g (n : Nat) := scFin_limit ρ i n i.succ (.lit B) (Nat.succ_ne_self _)
          List.not_mem_nil List.not_mem_nil
        constructor
        · rintro ⟨n,test,t⟩
          refine ⟨n,?_,t⟩
          intro j eq
          cases eq
          exact (g _).mp test
        exact fun ⟨n,le,t⟩ => ⟨n,(g n).mpr (le B rfl),t⟩
    apply Iff.trans _ one.symm
    constructor
    · rintro ⟨x,c,pass,t⟩
      obtain ⟨n,v⟩ := rnum_cover ((sr_count d e o x).mp c)
      exact ⟨n,(limit n x v).mp pass,
        (ih (sr_assign w d (i := i) (regs := formulaRegisters body) env v)).mp t⟩
    rintro ⟨n,le,t⟩
    obtain ⟨x,v⟩ := rnum_total w n
    exact ⟨x,(sr_count d e o x).mpr (rnum_count v),(limit n x v).mpr le,
      (ih (sr_assign w d (i := i) (regs := formulaRegisters body) env v)).mpr t⟩
  | @bounded i k b row ne hi hk ok ih =>
    rw [scClean_boundRegs row ne hi hk] at env
    obtain ⟨eb,er⟩ := sr_split (a := termRegisters b)
      (b := removeRegister i (formulaRegisters row)) env
    have children : sr_budget cap ρ (boundedAt i k b row) ↔
        ∀ n, n ≤ evalNumber ρ b → sr_budget cap (Function.update ρ i n) row := by
      cases cap with
      | none => exact scReal_bounded ρ i k b ne hi hk ok
      | some B =>
        apply (scFin_bound ρ i k b (scFin_cut B row) ne hi hk).trans
        exact ⟨fun t n le => scFin_decided (scFin_eval_iff (scFin_cut_row ok B) _) (t n le),
          fun t n le no => no (t n le)⟩
    apply Iff.trans _ children.symm
    constructor
    · intro all n le
      obtain ⟨x,v⟩ := rnum_total w n
      obtain ⟨y,u⟩ := rnum_total w (evalNumber ρ b)
      exact (ih (sr_assign w d er v)).mp (all x y ((sr_count d e o x).mpr (rnum_count v))
        ((sr_value w d b eb y).mpr u) ((sr_le w d v u).mpr le))
    intro all x y c t le
    obtain ⟨n,v⟩ := rnum_cover ((sr_count d e o x).mp c)
    have u := (sr_value w d b eb y).mp t
    exact (ih (sr_assign w d er v)).mpr (all n ((sr_le w d v u).mp le))

theorem sr_positive_meaning (w : rw_marked Q e o f M D P) (d : sr_agree R Q)
    {φ : NFormula} (hs : Supported φ) {σ : Nat → X → Prop} {ρ : Nat → Nat}
    (env : sr_environment Q e o σ ρ (formulaRegisters φ)) :
    sr_positive R e o σ φ ↔ scReal ρ φ :=
  sr_eval_meaning w d (allow := fun _ => True) (cap := none)
    (fun _ _ _ => ⟨(fun _ _ eq => nomatch eq),fun _ => True.intro⟩) hs env

theorem sr_limited_meaning (w : rw_marked Q e o f M D P) (d : sr_agree R Q)
    {φ : NFormula} (hs : Supported φ) (hc : formulaRegisters φ = [])
    {n : Nat} (v : rnum_at Q e o n x) :
    sr_limited R e o φ x ↔ scThreshold (fun _ => 0) φ n = true := by
  apply Iff.trans _ (scFin_eval_iff (scFin_cut_row hs n) (fun _ => 0)).symm
  apply sr_eval_meaning w d (cap := some n) (allow := fun u => sr_below R e o u x)
    (σ := fun _ _ => False) (ρ := fun _ => 0) _ hs
  · rw [hc]
    exact fun _ h => False.elim (List.not_mem_nil h)
  intro m y u
  exact (sr_le w d u v).trans ⟨fun le _ eq => by cases eq; exact le,fun t => t n rfl⟩

/-- The accepted syntax is unchanged. In particular, the tree is
    checked against the original sentence, with its original binders. -/
theorem sr_positive_trace (w : rw_marked Q e o f M D P) (d : sr_agree R Q)
    {φ : NFormula} (hs : Supported φ) (hc : formulaRegisters φ = []) (σ : Nat → X → Prop) :
    sr_positive R e o σ φ ↔ ∃ p : TraceProof, infer p = some φ := by
  apply Iff.trans _ (scReal_trace (fun _ => 0) hs hc)
  apply sr_positive_meaning w d hs
  rw [hc]
  exact fun _ h => False.elim (List.not_mem_nil h)

/-- The two meanings agree for every formula of the earlier guarded
    fragment, including free assignments and unbounded outer witnesses. -/
theorem sr_positive_wide (w : rw_marked Q e o f M D P) (d : sr_agree R Q)
    {φ : NFormula} (h : scFin_Wide φ) {σ : Nat → X → Prop} {ρ : Nat → Nat}
    (env : sr_environment Q e o σ ρ (formulaRegisters φ)) :
    sr_positive R e o σ φ ↔ sr_formula R e o σ φ :=
  ((sr_positive_meaning w d (scFin_supported h) env).trans (scReal_wide ρ h)).trans
    (sr_meaning w d φ env).symm

/-- Truth for the original reading lies between direct row evaluation
    and its double negation. Each implication is proved on the same face. -/
theorem sr_positive_bounds (w : rw_marked Q e o f M D P) (d : sr_agree R Q)
    {φ : NFormula} (hs : Supported φ) (hc : formulaRegisters φ = []) (σ : Nat → X → Prop) :
    (sr_positive R e o σ φ → sr_formula R e o σ φ) ∧
      (sr_formula R e o σ φ → ¬ ¬ sr_positive R e o σ φ) := by
  have get := sr_positive_trace w d hs hc σ
  have old := sr_closed w d φ hc σ (fun _ => 0)
  constructor
  · intro h
    obtain ⟨p,t⟩ := get.mp h
    exact old.mpr (Concise.ConstructiveSoundness.trace_sound p φ t _)
  exact fun t no => scClean_weak φ hs hc _ (old.mp t) (fun h => no (get.mpr h))

#print axioms sr_eval
#print axioms sr_positive
#print axioms sr_limited
#print axioms sr_budget
#print axioms sr_eval_meaning
#print axioms sr_positive_meaning
#print axioms sr_limited_meaning
#print axioms sr_positive_trace
#print axioms sr_positive_wide
#print axioms sr_positive_bounds
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
