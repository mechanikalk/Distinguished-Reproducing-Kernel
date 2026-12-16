import GlueBranches

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.SectionGlue
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
variable {F : Type} [Fld F] {p q u v l m t w k : F} {a b c d x y z : F}

open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

open Probes (Entries)
open SectionBalance SectionLimit CycleForms PhaseGrowth
variable {X Y Z U V W : Pt F} {M N : Pt F → Pt F → Prop}

/-- In the constructed ordered example the greatest fixed relation
    is populated. Each live row has exactly two orientations. -/
theorem ordered_recurrence :
    let D := Euclid.Complex
    let K := Entries (compactPoint (F:=D))
    let R := Recurrent (compactPoint (F:=D)) negPoint po
    WholeComparison K ∧ Range.Unique K ∧ Reproducing D ∧
    (∀ X U, R X U ↔ Reuse compactPoint negPoint po R X U) ∧
    (∀ X, X≠po → ∃ U V, U≠V ∧ ∀ W, R X W ↔ W=U ∨ W=V) ∧
    (∀ X U, R X U → ∀ S, Range.Fixed K S → (S X ↔ S U)) := by
  intro D K R
  obtain ⟨uniq,rep,_,_⟩ := all_columns
  obtain ⟨a,sq,_,_⟩ := Euclid.phase
  have law := (ReflectionExamples.model_frame D).1
  exact ⟨comparison_one.mpr ⟨_,_,_,law⟩,uniq,rep,recurrent_fixed,
    fun _ nx => ⟨_,_,two_orientations sq nx⟩,fun _ _ h => (all_history h).2⟩

/-- Growth, the full signed comparisons, reproduction and a live
    individual-link fixed point can coexist with no reusable triangle.
    Even permitting an arbitrary relation in place of a function does
    not rescue the stronger fixed point in this field. -/
theorem individual_without_reuse :
    ∃ (D : Type) (_ : Fld D),
      let K := Entries (compactPoint (F:=D))
      let C := Candidate (compactPoint (F:=D)) negPoint po
      Separation D ∧ Range.Unique K ∧ Reproducing D ∧ Release.Expands K K ∧
      History.Continues K pe pf po ∧
      (∀ X, X≠po → ∃ U, C X U) ∧
      (∀ X U, C X U ↔ Update compactPoint negPoint po C X U) ∧
      (∀ X U : Pt D, ¬ Recurrent compactPoint negPoint po X U) ∧
      (∀ M : Pt D → Pt D → Prop, (∃ X U, M X U) →
        (∀ X U, M X U → Update compactPoint negPoint po M X U) →
        ¬ (∀ m, Growth.Stage K 2 m → ∀ X U, M X U →
          History.Visible K pe pf m X → History.Visible K pe pf m U)) := by
  obtain ⟨D,inst,sep,uniq,_,grow,cont,_,_,no⟩ := approximation_without_phase
  obtain ⟨H,pos,avg,_⟩ := sep.2.2.2.2.1
  have rep : Reproducing D := ⟨H,pos,avg⟩
  have empty : ∀ X U : Pt D, ¬ Recurrent compactPoint negPoint po X U :=
    fun _ _ cell => no ((recurrent_iff_reply D).mp ⟨_,_,cell⟩)
  refine ⟨D,inst,sep,uniq,rep,grow,cont,candidate_supply rep,greatest_step,empty,?_⟩
  rintro M ⟨X,U,m⟩ step h
  exact empty X U ⟨M,(stage_two_iff step).mp h,m⟩

/-- Even an existing recurrent relation need not fill all the old
    projection intervals. The fixed point claim is internal to a table. -/
theorem recurrence_without_descent :
    ∃ (D : Type) (_ : Fld D),
      Range.Unique (Entries (compactPoint (F:=D))) ∧ Reproducing D ∧ ComplexOverFixed D ∧
      (∃ X U : Pt D, Recurrent compactPoint negPoint po X U) ∧
      ¬ ∃ p : D, JointTail (fun n => (limitsAt (invDiag (pe : Pt D)) n).2) (fun _ => p) := by
  obtain ⟨D,inst,uniq,cx,rep,reply,no,_⟩ := phase_without_totality
  exact ⟨D,inst,uniq,rep,cx,(recurrent_iff_reply D).mpr reply,no⟩

#print axioms ordered_recurrence
#print axioms individual_without_reuse
#print axioms recurrence_without_descent
end Concise.FieldModel.SectionGlue
