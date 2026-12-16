import RepeatSelection

/-!
Positive tests for the common response. The local return and report
hypotheses remain explicit. A symmetry may relate unused points, so the
output test asks it to move a label the response actually produces.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

namespace Concise.FieldModel.SymmetryReview

open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidenceDiagram.LocalBook.Profile.Seed (Agree)
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open EdgeTest

variable {X : Type} {K : X → X → X → Prop} {e f o : X}

def HasRow (L : X → X → X → Prop) (x : X) := ∃ y z, L x y z

def Output (L : X → X → X → Prop) (z : X) := ∃ x y, L x y z

def MovesOutput (L : X → X → X → Prop) :=
  ∃ D i j, Corresponds D L L ∧ D i j ∧ i ≠ j ∧ Output L i

theorem MovesOutput.two (move : MovesOutput K) :
    ∃ i j, i ≠ j ∧ Output K i ∧ Output K j := by
  obtain ⟨_,i,j,d,ij,ne,x,y,a⟩ := move
  obtain ⟨u,xu⟩ := d.1.1 x
  obtain ⟨v,yv⟩ := d.1.1 y
  exact ⟨i,j,ne,⟨x,y,a⟩,u,v,(d.2 xu yv ij).mp a⟩

section
variable (r : ReturnsAt K e f o) (h : Repeat.Reports K e o)
include r h

/-- The unit need occur as a row only once. No column or value is prescribed. -/
theorem unit_row_iff :
    HasRow (Common.Shared K e) e ↔ Agree K (Common.Shared K e) := by
  constructor
  · rintro ⟨a,b,v⟩
    apply (Repeat.fixed_hits r h).mpr
    exact ((Repeat.simultaneous r h e a b).mp v).2.resolve_left
      (fun z => r.spine.unit (z.1.symm ▸ r.spine.origin))
  intro g
  obtain ⟨b,_,v,_⟩ := ActionFrame.value r e e
  exact ⟨e,b,(g e e b).mp v⟩

theorem all_rows_iff :
    (∀ x, HasRow (Common.Shared K e) x) ↔ Agree K (Common.Shared K e) := by
  refine ⟨fun rows => (unit_row_iff r h).mp (rows e),?_⟩
  intro g x
  obtain ⟨b,_,v,_⟩ := ActionFrame.value r x e
  exact ⟨e,b,(g x e b).mp v⟩

/-- The response produces the unit at the origin even if all else is lost.
    Reusing its own outputs therefore suffices. -/
theorem reuse_iff :
    (∀ x, Output (Common.Shared K e) x → HasRow (Common.Shared K e) x) ↔
      Agree K (Common.Shared K e) := by
  exact ⟨fun use => (unit_row_iff r h).mp (use e ⟨o,o,fun _ s => Common.centre r s⟩),
    fun g x _ => (all_rows_iff r h).mpr g x⟩

/-- The original graph generates distinct labels exchanged by its mirror. -/
theorem original_moves_output : MovesOutput K := by
  obtain ⟨i,j,ne,_,adj,_,_,phase,_⟩ := ActionFrame.two_phases r (Repeat.roots r h)
  obtain ⟨x,_,v,_⟩ := (phase i).mpr (.inl rfl)
  exact ⟨_,i,j,(SymmetryTest.mirror_graph r).1,adjoint_motion r.spine adj,ne,x,e,v⟩

/-- Two different generated labels suffice. Neither is specified in advance. -/
theorem two_outputs_iff :
    (∃ i j, i ≠ j ∧ Output (Common.Shared K e) i ∧ Output (Common.Shared K e) j) ↔
      Agree K (Common.Shared K e) := by
  constructor
  · rintro ⟨i,j,ne,⟨x,y,a⟩,⟨u,v,b⟩⟩
    apply (Repeat.fixed_hits r h).mpr
    obtain ⟨ka,⟨rfl,rfl⟩|hits⟩ := (Repeat.simultaneous r h x y i).mp a
    case inr => exact hits
    obtain ⟨kb,⟨rfl,rfl⟩|hits⟩ := (Repeat.simultaneous r h u v j).mp b
    case inr => exact hits
    exact (ne (ActionFrame.single r ka kb)).elim
  intro g
  obtain ⟨i,j,ne,⟨x,y,a⟩,u,v,b⟩ := (original_moves_output r h).two
  exact ⟨i,j,ne,⟨x,y,(g x y i).mp a⟩,u,v,(g u v j).mp b⟩

/-- Equality of the output domains requires no prescribed input pair. -/
theorem outputs_iff :
    (∀ z, Output K z ↔ Output (Common.Shared K e) z) ↔ Agree K (Common.Shared K e) := by
  constructor
  · intro keep
    obtain ⟨i,j,ne,a,b⟩ := (original_moves_output r h).two
    exact (two_outputs_iff r h).mp ⟨i,j,ne,(keep i).mp a,(keep j).mp b⟩
  intro g z
  exact exists_congr fun x => exists_congr fun y => g x y z

theorem moves_output_iff :
    MovesOutput (Common.Shared K e) ↔ Agree K (Common.Shared K e) := by
  constructor
  · exact fun m => (two_outputs_iff r h).mp m.two
  intro g
  obtain ⟨D,i,j,d,ij,ne,a⟩ := original_moves_output r h
  refine ⟨D,i,j,⟨d.1,?_⟩,ij,ne,((outputs_iff r h).mpr g i).mp a⟩
  intro x y z u v w xu yv zw
  exact (g x y z).symm.trans ((d.2 xu yv zw).trans (g u v w))

end

theorem law_iff_live_domain (h : Repeat.Reports K e o)
    (edges : LocalEdges K e f) (orbit : OrbitEquation K e f o) :
    Repeat.Law K e f o ↔
      ∀ x, Output (Common.Shared K e) x → HasRow (Common.Shared K e) x := by
  have r := Repeat.local_geometry h orbit edges
  exact (Repeat.criterion K).trans
    ⟨fun p => (reuse_iff r h).mpr p.2.2,fun use => ⟨r,h,(reuse_iff r h).mp use⟩⟩

/-- Even one output used again as a first input suffices. The witness
    names neither a mark nor an original comparison. -/
theorem one_reuse_iff (r : ReturnsAt K e f o) (h : Repeat.Reports K e o) :
    (∃ x, Output (Common.Shared K e) x ∧ HasRow (Common.Shared K e) x) ↔
      Agree K (Common.Shared K e) := by
  constructor
  · rintro ⟨x,⟨a,b,v⟩,row⟩
    obtain ⟨k,⟨rfl,rfl⟩|hits⟩ := (Repeat.simultaneous r h a b x).mp v
    · have xe : x=e := ActionFrame.single r k (r.1.1 _)
      exact (unit_row_iff r h).mp (xe ▸ row)
    exact (Repeat.fixed_hits r h).mpr hits
  intro g
  exact ⟨e,⟨o,o,fun _ s => Common.centre r s⟩,(unit_row_iff r h).mpr g⟩

#print axioms MovesOutput.two
#print axioms unit_row_iff
#print axioms all_rows_iff
#print axioms reuse_iff
#print axioms original_moves_output
#print axioms two_outputs_iff
#print axioms outputs_iff
#print axioms moves_output_iff
#print axioms law_iff_live_domain
#print axioms one_reuse_iff

end Concise.FieldModel.SymmetryReview
