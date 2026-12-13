import NativePairedActionsMove
import NativePairedActionsRecover

/-! Moving by the unit identifies precisely those representatives with
equal incidence rows. Either all table rows or all table columns detect
the same relation. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
open Generation
variable {X : Type} {K : X → X → X → Prop} {e f o x y : X}
variable (d : Datum K e f o)
include d

theorem datum_rows : SameRow (KernelEdges K) x y ↔ ∀ u z, K x u z ↔ K y u z := by
  constructor
  · intro r u
    exact (pencil_data_iff.mpr d).2.1 x u y u
      (fun _ _ => exists_congr fun w => and_congr Iff.rfl (r w))
  · intro h u
    exact exists_congr fun z => exists_congr fun _ => and_congr (h u z) Iff.rfl

theorem datum_row_action : Action K o (SameRow (KernelEdges K)) Eq := by
  have rows : Generation.Parallel (KernelEdges K) (SameRow (KernelEdges K)) := by
    refine ⟨fun x => ⟨x,fun _ => Iff.rfl⟩,fun x => ⟨x,fun _ => Iff.rfl⟩,?_⟩
    intro _ _ _ _ _ _ m n
    exact ⟨fun g a r => (m a).symm.trans ((g a r).trans (n a)),
      fun g a r => (m a).trans ((g a r).trans (n a).symm)⟩
  refine ⟨rows,(action_id K o).cols,fun _ => Iff.rfl,rfl,?_⟩
  rintro _ u _ _ s rfl
  exact (datum_rows d).mp s u

theorem datum_identity : Move K e o e x y ↔ SameRow (KernelEdges K) x y :=
  ⟨(datum_frame d).identity,fun r => ⟨_,_,datum_row_action d,fun _ => Iff.rfl,r⟩⟩

theorem datum_columns : SameRow (KernelEdges K) x y ↔ ∀ u z, K u x z ↔ K u y z := by
  constructor
  · intro s u
    exact (reverse_action d (datum_row_action d)).labels (rfl : u=u) s
  · intro h u
    have col : KernelEdges K u x ↔ KernelEdges K u y :=
      exists_congr fun z => exists_congr fun _ => and_congr (h u z) Iff.rfl
    exact ⟨fun g => d.spine.symmetric (col.mp (d.spine.symmetric g)),
      fun g => d.spine.symmetric (col.mpr (d.spine.symmetric g))⟩

#print axioms datum_rows
#print axioms datum_row_action
#print axioms datum_identity
#print axioms datum_columns
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
