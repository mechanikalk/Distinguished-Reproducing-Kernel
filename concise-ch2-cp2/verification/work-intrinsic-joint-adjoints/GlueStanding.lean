import GlueFixed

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

/-- All previous observation scales and all radial fixed sets agree
    on a point and any recurrent image. -/
theorem all_history (cell : Recurrent compactPoint negPoint po X U) :
    let K := Entries (compactPoint (F:=F))
    (∀ m, History.Visible K pe pf m X ↔ History.Visible K pe pf m U) ∧
    (∀ S, Range.Fixed K S → (S X ↔ S U)) := by
  intro K
  have r := (ReflectionExamples.model_frame F).1
  have x : K X X (compactPoint X X) := rfl
  have u : K U U (compactPoint X X) := (recurrent_diagonal.mp cell).2
  have k := (Range.same_radius r x u).mpr rfl
  refine ⟨fun _ => (History.visible_iff r x).trans (History.visible_iff r u).symm,?_⟩
  intro S fix
  have down := ((Range.fixed_iff r).mp fix).2.1
  exact ⟨fun h => down _ _ h k.2,fun h => down _ _ h k.1⟩

/-- The test point and its original resolving scale have already
    occurred after two raw comparison updates. -/
theorem old_resolution (F : Type) [Fld F] :
    let K := Entries (compactPoint (F:=F))
    Growth.Stage K 1 pe ∧ Growth.Stage K 2 (compactPoint pe pe) ∧
    History.Visible K pe pf (compactPoint pe pe) pe := by
  intro K
  have r := (ReflectionExamples.model_frame F).1
  have old : Growth.Stage K 1 pe := .inr ⟨po,po,r.spine.origin,r.spine.origin,r.1.1 po⟩
  exact ⟨old,.inr ⟨pe,pe,old,old,rfl⟩,visible_self pe⟩

/-- For a relation already retaining individual edges, preserving
    every earlier observation is equivalent to reusing both endpoints.
    Even testing only the generated scales of stage two is sufficient. -/
theorem stage_two_iff (step : ∀ X U, M X U → Update compactPoint negPoint po M X U) :
    let K := Entries (compactPoint (F:=F))
    (∀ m, Growth.Stage K 2 m → ∀ X U, M X U →
      History.Visible K pe pf m X → History.Visible K pe pf m U) ↔
    (∀ X U, M X U → Reuse compactPoint negPoint po M X U) := by
  intro K
  constructor
  · intro keep
    obtain ⟨_,generated,visible⟩ := old_resolution F
    exact (old_scale_iff step pe_ne).mp (fun _ m => keep _ generated _ _ m visible)
  intro carry m _ X U cell
  exact ((all_history ⟨M,carry,cell⟩).1 m).mp

theorem old_comparisons_iff (step : ∀ X U, M X U → Update compactPoint negPoint po M X U) :
    let K := Entries (compactPoint (F:=F))
    (∀ m, ∀ X U, M X U →
      History.Visible K pe pf m X → History.Visible K pe pf m U) ↔
    (∀ X U, M X U → Reuse compactPoint negPoint po M X U) := by
  intro K
  exact ⟨fun all => (stage_two_iff step).mp (fun m _ => all m),
    fun carry m _ _ cell => ((all_history ⟨M,carry,cell⟩).1 m).mp⟩

#print axioms all_history
#print axioms old_resolution
#print axioms stage_two_iff
#print axioms old_comparisons_iff
end Concise.FieldModel.SectionGlue
