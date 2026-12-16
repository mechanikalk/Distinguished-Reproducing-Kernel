import GapRecovery

/- Every recovered address has a listed instruction whose premises omit
   the output address. At a finite level the rule is drawn on the points,
   validated, and checked. Each subsequent level is covered as well. -/
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile


open NativeClosureProof (Rule Holds Valid Interpretation)

theorem supported_instruction_iff (r : ReturnsAt K e f o) :
    let P := Links K
    let V := unionMeaning P e f i
    ((∀ j, ∃ a : Rule, Listed a ∧ a.2=j ∧ j ∉ a.1 ∧ Holds V a.1 ∧ Valid V a) ↔
      TotalSupport P e f o ∧ CoordinateRecovery P e f o i) := by
  apply Iff.trans _ (three_iff_contact r)
  apply Iff.trans _ union_complete
  constructor
  · intro rules j
    obtain ⟨a,_,rfl,_,hs,good⟩ := rules j
    exact good hs
  intro all j
  obtain ⟨a,h,eq⟩ := listed_cover j
  exact ⟨a,h,eq,eq ▸ listed_proper h,fun n _ => all n,fun _ => all a.2⟩

theorem checked_recovery (r : ReturnsAt K e f o) (s : TotalSupport (Links K) e f o)
    (u : CoordinateRecovery (Links K) e f o i) :
    let P := Links K
    let V := unionMeaning P e f i
    (∀ j, V j) ∧
    (∀ W : Interpretation, InfiniteEquation W → (∃ j, W j) → ∀ j, W j ↔ V j) ∧
    VerifiedBit K (∀ j, ∃ n xs k, let l := levels P e f i n
      j<l.count ∧ j ∉ xs ∧ Holds V xs ∧
      LocalCheck.check l.table (xs,[j]) [k]=true ∧
      Provable (Formula.consequence l.table (xs,[j])) ∧
      Forced P e f (Formula.consequence l.table (xs,[j])) ∧
      V l.count ∧ l.assertion P e f i) ∧
    VerifiedBit K (∀ a : Rule, Listed a →
      a.2 ∉ a.1 ∧ Valid V a ∧
      ∃ n w k, let l := levels P e f i n
        a ∈ l.table ∧ OnPoints P e f l.table l.value w ∧
        (Formula.instruction a).Draw P e f w e ∧
        LocalCheck.check l.table (a.1,[a.2]) [k]=true ∧
        V l.count ∧ l.assertion P e f i) ∧
    VerifiedBit K (∀ n, (levels P e f i n).assertion P e f i) := by
  have h := (three_iff_contact r).mpr ⟨s,u⟩
  have g := solution_projects.mpr h.membership
  have v := r.source.verified
  exact ⟨union_complete.mpr h,fun _ => g.unique_values,(v _).mpr g.finite_recovery,
    (v _).mpr (fun _ => g.rule_recovery),(v _).mpr fun n => (adequate _ _ _ _ n).justified h⟩

/-- Existence of a whole table realizing the original rules reduces
    to the swept incidence problem with the original infinite equation. -/
theorem realization_exists_iff :
    (∃ (X : Type) (K : X → X → X → Prop), WholeComparison K ∧
      ∃ Q e f i, RealizesKernel Q e f i K) ↔
    (∃ (X : Type) (Q : X → X → Prop) (e f i : X), InfiniteEquation (unionMeaning Q e f i) ∧
      Sweep Q e) := by
  constructor
  · rintro ⟨X,K,w,Q,e,f,i,g⟩
    obtain ⟨_,_,o,r⟩ := comparison_one.mp w
    exact ⟨X,Q,e,f,i,solution_projects.mpr g.1.membership,
      trials_unmarked_sweep g.1 (realizes_links g) r.1.2.1 r.1.2.2.1 r.1.2.2.2.1⟩
  rintro ⟨X,Q,e,f,i,eq,sw⟩
  have h := eq.geometry
  obtain ⟨_,z⟩ := (panel_of_three h).reflection.origin
  obtain ⟨_,_,_,r,_⟩ := same_origin_support h sw z
  exact ⟨X,_,datum_full r.datum,Q,e,f,i,h,(panel_of_three h).dual_iff true⟩

#print axioms supported_instruction_iff
#print axioms checked_recovery
#print axioms realization_exists_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
