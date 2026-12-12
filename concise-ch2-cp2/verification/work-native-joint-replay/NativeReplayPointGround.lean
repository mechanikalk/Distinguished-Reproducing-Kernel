import NativeReplayApart
import NativeReplaySecants

/-! A second route uses only incidence diagrams for integer operations,
order and all drawing comparisons. Its extra local conditions on unit
steps follow from the first route. Neither route implies the other by
definition. -/
set_option genInjectivity false
set_option maxHeartbeats 1800000
namespace Concise.NativeIncidenceDiagram
variable {X : Type} {Q : X → X → Prop} {e f i : X}

structure PointGround (Q : X → X → Prop) (e f i : X) : Prop where
  noBox : ¬ Box Q
  grid : LeanPencils Q e f
  finite : LeanDrawings Q e f i
  units : UnitSteps Q e f
  limits : PointTests Q e f i

def PointPair (k j : X → X → X) :=
  let Q := Incidence k
  ∃ e f i, PointGround Q e f i ∧ Secants Q e f k j

theorem PointGround.integers (h : PointGround Q e f i) : IntegerSteps Q e f :=
  h.units.steps h.limits h.grid h.finite

theorem PointGround.codes (h : PointGround Q e f i) : CodeAgreement Q e f :=
  compare_from_equal h.integers.equal_iff

theorem PointGround.ground (h : PointGround Q e f i) : Ground Q e f i := by
  obtain ⟨r,m⟩ := (h.codes.tests i).mp h.limits
  exact ⟨h.noBox,h.grid,h.finite,r,m⟩

theorem Ground.point (h : Ground Q e f i) : PointGround Q e f i := by
  obtain ⟨C,rfl,rfl,rfl⟩ := h.chart
  have s := chart_steps C
  have c := compare_from_equal s.equal_iff
  exact ⟨h.noBox,h.grid,h.finite,s.units,(c.tests _).mpr ⟨h.rapid,h.hits⟩⟩

theorem point_ground_iff : PointGround Q e f i ↔ Ground Q e f i :=
  ⟨PointGround.ground,Ground.point⟩

theorem point_calibration : PointGround Q e f i ↔ ¬ Box Q ∧ Calibrates Q e f i :=
  point_ground_iff.trans ground_calibrates

theorem point_pair_iff (k j : X → X → X) : PointPair k j ↔ Recognizes k j := by
  rw [← from_chords_iff]
  simp only [PointPair,FromChords,point_ground_iff]

theorem point_return (Q : X → X → Prop) :
    (∃ e f i, PointGround Q e f i) ↔ ∃ k j, PointPair k j ∧ Incidence k=Q := by
  simp only [point_ground_iff,point_pair_iff,← return_iff,← admits_ground_iff,AdmitsGround]

#print axioms PointGround
#print axioms PointPair
#print axioms PointGround.integers
#print axioms PointGround.codes
#print axioms PointGround.ground
#print axioms point_ground_iff
#print axioms point_pair_iff
#print axioms point_return
end Concise.NativeIncidenceDiagram
