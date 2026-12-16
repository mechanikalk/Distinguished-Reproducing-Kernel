import SearchCore
import RowProduct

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

/-- Registers hold predicates on names. A literal uses the generated
    successor graph. Addition and multiplication are relations of R. -/
def sr_term (R : X → X → Prop) (e o : X) (σ : Nat → X → Prop) : ATerm → X → Prop
  | .lit n => rnum_at R e o n
  | .ref i => σ i
  | .plus a b => fun z => ∃ x y, sr_term R e o σ a x ∧ sr_term R e o σ b y ∧ IntrinsicSum R x y z
  | .times a b => fun z => ∃ x y, sr_term R e o σ a x ∧ sr_term R e o σ b y ∧ sr_product R e o x y z

/-- Quantifiers range over generated rows. An assignment to i puts
    the entire row into the register. Equality means common output. -/
def sr_formula (R : X → X → Prop) (e o : X) (σ : Nat → X → Prop) : NFormula → Prop
  | .equal a b => ∃ z, sr_term R e o σ a z ∧ sr_term R e o σ b z
  | .conj a b => sr_formula R e o σ a ∧ sr_formula R e o σ b
  | .disj a b => sr_formula R e o σ a ∨ sr_formula R e o σ b
  | .neg a => ¬ sr_formula R e o σ a
  | .existsReg i a => ∃ x, rc_count R e o x ∧
      sr_formula R e o (Function.update σ i (fun y => SameRow R y x)) a
termination_by structural φ => φ

/-- A register need only have a meaning where it occurs freely. -/
def sr_environment (Q : X → X → Prop) (e o : X) (σ : Nat → X → Prop)
    (ρ : Nat → Nat) (regs : List Nat) :=
  ∀ i, i ∈ regs → ∀ x, σ i x ↔ rnum_at Q e o (ρ i) x

variable {σ : Nat → X → Prop} {ρ : Nat → Nat}

theorem sr_split {a b : List Nat} (env : sr_environment Q e o σ ρ (a ++ b)) :
    sr_environment Q e o σ ρ a ∧ sr_environment Q e o σ ρ b := by
  have left (xs : List Nat) (i : Nat) (p : i ∈ xs) : i ∈ xs ++ b := by
    induction p with
    | head => exact .head _
    | tail j _ ih => exact .tail j ih
  have right (xs : List Nat) (i : Nat) (p : i ∈ b) : i ∈ xs ++ b := by
    induction xs with
    | nil => exact p
    | cons j _ ih => exact .tail j ih
  exact ⟨fun i p => env i (left a i p),fun i p => env i (right a i p)⟩

theorem sr_assign (w : rw_marked Q e o f M D P) (d : sr_agree R Q)
    {i n : Nat} {regs : List Nat} (env : sr_environment Q e o σ ρ (removeRegister i regs))
    (v : rnum_at Q e o n x) :
    sr_environment Q e o (Function.update σ i (fun y => SameRow R y x))
      (Function.update ρ i n) regs := by
  intro j hj y
  by_cases h : j = i
  · subst j
    rw [Function.update_self,Function.update_self]
    exact (d.1 y x).trans ⟨fun p => rnum_move w v (am_rev p),fun t => rnum_unique w t v⟩
  rw [Function.update_of_ne h,Function.update_of_ne h]
  exact env j ((mem_removeRegister i j regs).mpr ⟨h,hj⟩) y

theorem sr_value (w : rw_marked Q e o f M D P) (d : sr_agree R Q) (a : ATerm)
    (env : sr_environment Q e o σ ρ (termRegisters a)) (z : X) :
    sr_term R e o σ a z ↔ rnum_at Q e o (evalNumber ρ a) z := by
  induction a generalizing z with
  | lit n => exact sr_numeral d e o n z
  | ref i => exact env i (.head _) z
  | plus a b ha hb =>
    obtain ⟨ea,eb⟩ := sr_split (a := termRegisters a) (b := termRegisters b) env
    constructor
    · rintro ⟨x,y,u,v,s⟩
      exact rnum_add w ((ha ea x).mp u) ((hb eb y).mp v) ((d.2 x y z).mp s)
    intro r
    obtain ⟨x,u⟩ := rnum_total w (evalNumber ρ a)
    obtain ⟨y,v⟩ := rnum_total w (evalNumber ρ b)
    exact ⟨x,y,(ha ea x).mpr u,(hb eb y).mpr v,(d.2 x y z).mpr ((rnum_add_iff w u v).mpr r)⟩
  | times a b ha hb =>
    obtain ⟨ea,eb⟩ := sr_split (a := termRegisters a) (b := termRegisters b) env
    constructor
    · rintro ⟨x,y,u,v,s⟩
      exact (sr_multiply w d ((ha ea x).mp u) ((hb eb y).mp v)).mp s
    intro r
    obtain ⟨x,u⟩ := rnum_total w (evalNumber ρ a)
    obtain ⟨y,v⟩ := rnum_total w (evalNumber ρ b)
    exact ⟨x,y,(ha ea x).mpr u,(hb eb y).mpr v,(sr_multiply w d u v).mpr r⟩

/-- This interpretation covers the full arithmetic syntax, independently
    of the smaller fragment for which proof search is being studied. -/
theorem sr_meaning (w : rw_marked Q e o f M D P) (d : sr_agree R Q) (φ : NFormula)
    (env : sr_environment Q e o σ ρ (formulaRegisters φ)) :
    sr_formula R e o σ φ ↔ numberFormula ρ φ := by
  induction φ generalizing σ ρ with
  | equal a b =>
    obtain ⟨ea,eb⟩ := sr_split (a := termRegisters a) (b := termRegisters b) env
    constructor
    · rintro ⟨z,u,v⟩
      exact rnum_faithful w ((sr_value w d a ea z).mp u) ((sr_value w d b eb z).mp v) am_refl
    intro eq
    change evalNumber ρ a = evalNumber ρ b at eq
    obtain ⟨z,h⟩ := rnum_total w (evalNumber ρ a)
    exact ⟨z,(sr_value w d a ea z).mpr h,(sr_value w d b eb z).mpr (eq ▸ h)⟩
  | conj a b ha hb =>
    obtain ⟨ea,eb⟩ := sr_split (a := formulaRegisters a) (b := formulaRegisters b) env
    exact ⟨fun h => ⟨(ha ea).mp h.1,(hb eb).mp h.2⟩,
      fun h => ⟨(ha ea).mpr h.1,(hb eb).mpr h.2⟩⟩
  | disj a b ha hb =>
    obtain ⟨ea,eb⟩ := sr_split (a := formulaRegisters a) (b := formulaRegisters b) env
    exact ⟨Or.imp (ha ea).mp (hb eb).mp,Or.imp (ha ea).mpr (hb eb).mpr⟩
  | neg a ha => exact ⟨fun h t => h ((ha env).mpr t),fun h t => h ((ha env).mp t)⟩
  | existsReg i a ha =>
    constructor
    · rintro ⟨x,c,t⟩
      obtain ⟨n,v⟩ := rnum_cover ((sr_count d e o x).mp c)
      exact ⟨n,(ha (sr_assign w d (i := i) (regs := formulaRegisters a) env v)).mp t⟩
    rintro ⟨n,t⟩
    obtain ⟨x,v⟩ := rnum_total w n
    exact ⟨x,(sr_count d e o x).mpr (rnum_count v),
      (ha (sr_assign w d (i := i) (regs := formulaRegisters a) env v)).mpr t⟩

theorem sr_closed (w : rw_marked Q e o f M D P) (d : sr_agree R Q) (φ : NFormula)
    (hc : formulaRegisters φ = []) (σ : Nat → X → Prop) (ρ : Nat → Nat) :
    sr_formula R e o σ φ ↔ numberFormula ρ φ := by
  apply sr_meaning w d
  rw [hc]
  exact fun _ h => False.elim (List.not_mem_nil h)

/-- Every accepted proof, even with free registers, is valid under the
    corresponding valuation on the selected face. -/
theorem sr_sound (w : rw_marked Q e o f M D P) (d : sr_agree R Q)
    {φ : NFormula} {p : TraceProof} (ok : Concise.ConstructiveTraceChecker.infer p = some φ)
    (env : sr_environment Q e o σ ρ (formulaRegisters φ)) : sr_formula R e o σ φ :=
  (sr_meaning w d φ env).mpr (Concise.ConstructiveSoundness.trace_sound p φ ok ρ)

#print axioms sr_term
#print axioms sr_formula
#print axioms sr_environment
#print axioms sr_split
#print axioms sr_assign
#print axioms sr_value
#print axioms sr_meaning
#print axioms sr_closed
#print axioms sr_sound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
