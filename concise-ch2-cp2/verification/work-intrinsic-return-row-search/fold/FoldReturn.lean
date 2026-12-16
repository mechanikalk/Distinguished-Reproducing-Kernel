import SignedExactSentence
import FoldSearch
import RowRecovery

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same)
open Release RayCycle RowsTurn Temperature Ordered PolarCode Positive ScriptSign

open Drk.Logicality.NativeArithmetic
open Concise.ConstructiveScope
open Concise.ConstructiveTraceChecker (infer)

variable {X : Type} {Q : X → X → Prop} {e o f : X} {K L : X → X → X → Prop}
variable {φ : NFormula}

/-- Keep the old reference line at every stage. As the test changes,
    the contacts between retained names remain the original ones. -/
theorem sr_fold_union (h : hs_exact_exchange Q e o) (b : Nat → Bool)
    (grows : ∀ n m, n ≤ m → b n = true → b m = true) :
    let V := fun n x => Aligned Q e x ∨ b n = true
    let R := fun n => hs_exact_slice Q e (b n = true)
    let U := hs_exact_slice Q e (∃ n, b n = true)
    (∀ n m, n ≤ m → ∀ x, V n x → V m x) ∧
    (∀ x, (Aligned Q e x ∨ ∃ n, b n = true) ↔ ∃ n, V n x) ∧
    (∀ n, ((∃ a z, hs_exact_local (R n) a z) ↔ Concise.ContactInput.datum (R n)) ∧
      (Concise.ContactInput.datum (R n) ↔ b n = true)) ∧
    (Concise.ContactInput.datum U ↔ ∃ n, ∃ a z, hs_exact_local (R n) a z) ∧
    ((∃ a z, hs_exact_local U a z) ↔ ¬ ¬ ∃ n, ∃ a z, hs_exact_local (R n) a z) := by
  intro V R U
  have test (n : Nat) : (∃ a z, hs_exact_local (R n) a z) ↔ b n = true :=
    (hs_exact_slice_possible h (b n = true)).trans
      ⟨scFin_decided (b := b n) Iff.rfl,fun t no => no t⟩
  have someTest : (∃ n, b n = true) ↔ ∃ n, ∃ a z, hs_exact_local (R n) a z :=
    ⟨fun ⟨n,t⟩ => ⟨n,(test n).mpr t⟩,fun ⟨n,t⟩ => ⟨n,(test n).mp t⟩⟩
  refine ⟨fun n m le => (hs_exact_slice_inclusion h _ _).mpr (grows n m le),?_,?_,
    (hs_exact_slice_truth h _).trans someTest,(hs_exact_slice_possible h _).trans ?_⟩
  · intro x
    constructor
    · rintro (a|⟨n,t⟩)
      · exact ⟨0,.inl a⟩
      exact ⟨n,.inr t⟩
    rintro ⟨n,a|t⟩
    · exact .inl a
    exact .inr ⟨n,t⟩
  · intro n
    have full := hs_exact_slice_truth h (b n = true)
    exact ⟨(test n).trans full.symm,full⟩
  exact ⟨fun nn no => nn (fun a => no (someTest.mp a)),
    fun nn no => nn (fun a => no (someTest.mpr a))⟩

/-- On every finite stage a local witness suffices. Asking whether the
    same holds for these unions alone is the original search question.
    The right-hand side quantifies over finite one-register tests only. -/
theorem sr_fold_complete (h : hs_exact_exchange Q e o) :
    scOne_complete ↔
    ∀ j row, scFin_Row row → formulaRegisters (.existsReg j row) = [] →
      let b := fun n => scFin_eval (Function.update (fun _ => 0) j n) row
      (∀ n m, n ≤ m → b n = true → b m = true) →
      let U := hs_exact_slice Q e (∃ n, b n = true)
      (∃ a z, hs_exact_local U a z) →
        ∃ n, ∃ a z, hs_exact_local (hs_exact_slice Q e (b n = true)) a z := by
  apply (scOne_agree.symm.trans scFold_single).trans
  constructor
  · intro find j row fin cl b grows U localTest
    have hit := find j row fin cl grows ((hs_exact_slice_possible h _).mp localTest)
    exact (sr_fold_union h b grows).2.2.2.1.mp ((hs_exact_slice_truth h _).mpr hit)
  intro reflect j row fin cl b grows nn
  have stage := reflect j row fin cl grows ((hs_exact_slice_possible h _).mpr nn)
  exact (hs_exact_slice_truth h _).mp ((sr_fold_union h b grows).2.2.2.1.mpr stage)

/-- A full return anywhere in the union gives the exact transition
    budget. The first such stage also fixes the search from every start. -/
theorem sr_fold_first (h : hs_exact_exchange Q e o) (hs : Supported φ)
    (hc : formulaRegisters φ = []) :
    let b := scThreshold (fun _ => 0) φ
    let R := fun n => hs_exact_slice Q e (b n = true)
    let U := hs_exact_slice Q e (scThreshold_hit φ)
    (∀ n, Concise.ContactInput.datum (R n) ↔
      ∃ p : TraceProof, infer p = some φ ∧ scTrace_weight p ≤ n) ∧
    (Concise.ContactInput.datum U ↔ ∃ p : TraceProof, infer p = some φ ∧
      (∀ n, Concise.ContactInput.datum (R n) ↔ scTrace_weight p ≤ n) ∧
      (∀ n, scTurn b n = n ↔ n = scTrace_weight p) ∧
      ∀ x, scIter b x (scTrace_weight p).succ = scTrace_weight p) := by
  intro b R U
  have atStage (n : Nat) := hs_exact_slice_truth h (b n = true)
  have allStages := hs_exact_slice_truth h (scThreshold_hit φ)
  refine ⟨fun n => (atStage n).trans (scThreshold_bounded _ φ hs hc n),?_⟩
  constructor
  · intro full
    obtain ⟨p,ok,test,_⟩ := scThreshold_best φ hs hc (allStages.mp full)
    have least : scLeast b (scTrace_weight p) :=
      ⟨(test _ _).mpr (Nat.le_refl _),fun n t => (test _ n).mp t⟩
    have fixed := (scTurn_fixed b _).mpr least
    refine ⟨p,ok,fun n => (atStage n).trans (test _ n),?_,scTurn_converges least⟩
    exact fun n => ⟨fun f => scLeast_unique ((scTurn_fixed b n).mp f) least,
      fun eq => (congrArg (scTurn b) eq).trans (fixed.trans eq.symm)⟩
  rintro ⟨p,ok,_⟩
  exact allStages.mpr ((scThreshold_trace φ hs hc).mpr ⟨p,ok⟩)

/-- Measure the stage with the recovered unit. All positive comparison
    targets give the same first return, with that very unit on both sides. -/
theorem sr_fold_motion {M D P : X → X → Prop} (w : rw_marked Q e o f M D P)
    (read : Concise.ContactInput.readings Q e K L) (pin : DistinctAxis Q e)
    (hs : Supported φ) (hc : formulaRegisters φ = [])
    {d x : X} (pd : ro_positive Q e o d) {n : Nat} (v : rnum_at Q e o n x) :
    let R := fun k => hs_exact_slice Q e (scThreshold (fun _ => 0) φ k = true)
    (∀ y a b, sr_motion Q e o K L φ d x y a b →
      (Concise.ContactInput.datum (R n) ↔ ¬ ro_less Q e o a e)) ∧
    (sr_motion Q e o K L φ d x x e e ↔
      Concise.ContactInput.datum (R n) ∧ ∀ m, Concise.ContactInput.datum (R m) → n ≤ m) := by
  intro R
  have live : ¬ Origin Q e := fun z => am_one_live w (hs_shift_blank z (ra_origin w))
  have scan := hs_exact_scan_build (rw_literal.mpr ⟨e,o,f,M,D,P,w⟩) live pin (ra_origin w)
  have h := hs_exact_exchange_iff.mpr ⟨scan,live⟩
  have stage (m : Nat) := hs_exact_slice_truth h (scThreshold (fun _ => 0) φ m = true)
  obtain ⟨⟨y,a,b,m⟩,law⟩ := sr_motion_read w read pin pd hs hc v
  refine ⟨fun t i j u => (stage n).trans (law t i j u).2.2.2.symm,?_⟩
  have first : (Concise.ContactInput.datum (R n) ∧
      ∀ k, Concise.ContactInput.datum (R k) → n ≤ k) ↔
      scLeast (scThreshold (fun _ => 0) φ) n :=
    ⟨fun t => ⟨(stage n).mp t.1,fun k r => t.2 k ((stage k).mpr r)⟩,
      fun t => ⟨(stage n).mpr t.1,fun k r => t.2 k ((stage k).mp r)⟩⟩
  have fixed := first.trans (((scTurn_fixed _ _).symm).trans (scThreshold_point φ hs hc n))
  constructor
  · intro same
    exact fixed.mpr ((law x e e same).2.2.1.mp rfl)
  intro initial
  have eq := (law y a b m).2.2.1.mpr (fixed.mp initial)
  have unit := (law y a b m).1.mp eq
  have point := (law y a b m).2.1.mp eq
  subst b
  subst a
  subst y
  exact m

#print axioms sr_fold_union
#print axioms sr_fold_complete
#print axioms sr_fold_first
#print axioms sr_fold_motion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
