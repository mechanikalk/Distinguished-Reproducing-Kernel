import RowSearch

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

/-- A shared finite formula runs on both signs. The relation is
    single-valued up to row agreement on the generated domain. -/
def sr_search (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (φ : NFormula) :=
  ∃ i ψ, scFin_Row ψ ∧ formulaRegisters (.existsReg i ψ) = [] ∧
    let A := sr_step (Links K) e o (sr_test (Links K) e o i ψ)
    let B := sr_step (Links L) e o (sr_test (Links L) e o i ψ)
    (∀ x y, A x y ↔ B x y) ∧
    (∀ x, rc_count (Links K) e o x → ∃ y, A x y ∧ ∀ z, B x z → SameRow Q y z) ∧
    (∀ x y, A x x → B y y → SameRow Q x y) ∧
    (∀ n x, rnum_at Q e o n x →
      (A x x ↔ ∃ p : TraceProof, infer p = some φ ∧ scTrace_weight p = n ∧
        ∀ q, infer q = some φ → n ≤ scTrace_weight q)) ∧
    ((∃ x, A x x ∧ B x x) ↔ ∃ p : TraceProof, infer p = some φ) ∧
    (∀ σ, sr_formula (Links K) e o σ φ → ¬ ¬ ∃ x, A x x ∧ B x x)

theorem sr_search_build (w : rw_marked Q e o f M D P)
    (a : sr_agree (Links K) Q) (b : sr_agree (Links L) Q)
    (φ : NFormula) (hs : Supported φ) (hc : formulaRegisters φ = []) :
    sr_search Q e o K L φ := by
  obtain ⟨i,ψ,fin,closed,run⟩ := sr_compile_test w φ hs hc
  let A := sr_step (Links K) e o (sr_test (Links K) e o i ψ)
  let B := sr_step (Links L) e o (sr_test (Links L) e o i ψ)
  let bit := scThreshold (fun _ => 0) φ
  have left {n : Nat} {x : X} (r : rnum_at Q e o n x) (y : X) :
      A x y ↔ rnum_at Q e o (scTurn bit n) y :=
    sr_turn w a hs (run _ a) r y
  have right {n : Nat} {x : X} (r : rnum_at Q e o n x) (y : X) :
      B x y ↔ rnum_at Q e o (scTurn bit n) y :=
    sr_turn w b hs (run _ b) r y
  have counted {x y : X} (t : A x y) : ∃ n, rnum_at Q e o n x :=
    rnum_cover ((sr_count a e o x).mp t.1)
  have same (x y : X) : A x y ↔ B x y := by
    constructor
    · intro t
      obtain ⟨n,v⟩ := counted t
      exact (right v y).mpr ((left v y).mp t)
    intro t
    obtain ⟨n,v⟩ := rnum_cover ((sr_count b e o x).mp t.1)
    exact (left v y).mpr ((right v y).mp t)
  have fixed {n : Nat} {x : X} (v : rnum_at Q e o n x) :
      A x x ↔ scTurn bit n = n := by
    apply (left v x).trans
    exact ⟨fun t => rnum_faithful w t v am_refl,fun eq => eq.symm ▸ v⟩
  have existence : (∃ x, A x x ∧ B x x) ↔ ∃ p : TraceProof, infer p = some φ := by
    apply Iff.trans _ (scThreshold_trace φ hs hc)
    constructor
    · rintro ⟨x,t,_⟩
      obtain ⟨n,v⟩ := counted t
      exact ⟨n,((scTurn_fixed bit n).mp ((fixed v).mp t)).1⟩
    rintro ⟨n,yes⟩
    obtain ⟨x,v⟩ := rnum_total w (scTurn bit n)
    have t := (fixed v).mpr ((scTurn_fixed bit _).mpr (scTurn_hit yes))
    exact ⟨x,t,(same x x).mp t⟩
  refine ⟨i,ψ,fin,closed,same,?_,?_,?_,existence,?_⟩
  · intro x c
    obtain ⟨n,v⟩ := rnum_cover ((sr_count a e o x).mp c)
    obtain ⟨y,u⟩ := rnum_total w (scTurn bit n)
    exact ⟨y,(left v y).mpr u,fun z t => rnum_unique w u ((right v z).mp t)⟩
  · intro x y tx ty
    obtain ⟨m,u⟩ := counted tx
    have ry := (same y y).mpr ty
    obtain ⟨n,v⟩ := counted ry
    exact (rnum_same w u v).mpr (scLeast_unique
      ((scTurn_fixed bit m).mp ((fixed u).mp tx)) ((scTurn_fixed bit n).mp ((fixed v).mp ry)))
  · intro n x v
    exact (fixed v).trans (scThreshold_point φ hs hc n)
  intro σ truth no
  have ht := (sr_closed w a φ hc σ (fun _ => 0)).mp truth
  exact scClean_weak φ hs hc _ ht (fun trace => no (existence.mpr trace))

#print axioms sr_search
#print axioms sr_search_build
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
