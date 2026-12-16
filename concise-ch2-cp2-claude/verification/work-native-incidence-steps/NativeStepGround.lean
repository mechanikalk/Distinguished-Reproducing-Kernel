import NativeStepMark
import NativeStepChart
import NativeStepSparse
import NativeStepPoleControl

/-! The observations and their common geometric tests. No integer
successor rule, chart, designated inverse or conjugation continuity
law is supplied. The interval tests still use signed literal syntax. -/
set_option genInjectivity false
set_option maxHeartbeats 2600000
namespace Concise.NativeIncidenceDiagram
open NativeRelationSelection (orthogonal)
open NativeFourFamilySearch (Candidate Search)
variable {X : Type} {Q : X → X → Prop} {e f i : X} {k j : X → X → X}
universe u

structure MotionGround (Q : X → X → Prop) (e f i : X) : Prop where
  noBox : ¬ Box Q
  moves : PencilMoves Q e f
  reflection : Reflection Q e f i
  projection : Projection Q e f
  sparse : SparseTests Q e f i

def MotionPair (k j : X → X → X) :=
  let Q := Incidence k
  ∃ e f i, MotionGround Q e f i ∧ JointSecants Q e f k j

/-- Construct the axis and its comparison language before passing
through any completed scalar chart. Rectangle exclusion is unused. -/
theorem PencilMoves.integer_language (p : PencilMoves Q e f) (r : Reflection Q e f i)
    (s : Projection Q e f) (h : SparseTests Q e f i) :
    LeanDrawings Q e f i ∧ UnitSteps Q e f ∧ IntegerSteps Q e f ∧ CodeAgreement Q e f := by
  have g := p.full_rays r s
  have d := p.drawings r g
  have u := p.units r g
  have a := h.integers p d u
  exact ⟨d,u,a,a.code_arithmetic⟩

theorem ClusterTests.upgrade (h : ClusterTests Q e f i) (p : LeanPencils Q e f)
    (d : LeanDrawings Q e f i) (c : CodeAgreement Q e f) : PointTests Q e f i := by
  refine ⟨?_,h.plus,h.times,h.conjugate,h.hit⟩
  intro a ha
  obtain ⟨x,hx⟩ := h.finish c p d ((c.rapid_agreement _ _).mp ha)
  exact ⟨x,(c.tends _ _ _).mpr hx⟩

theorem MotionGround.point (h : MotionGround Q e f i) : PointGround Q e f i := by
  obtain ⟨d,u,_,c⟩ := h.moves.integer_language h.reflection h.projection h.sparse
  have b := h.sparse.clusters h.moves h.reflection d u
  exact ⟨h.noBox,h.moves.grid,d,u,b.upgrade h.moves.grid d c⟩

theorem MotionGround.chart (h : MotionGround Q e f i) : MarkedChart Q e f i :=
  h.point.to_ground.chart

theorem MarkedChart.motions (h : MarkedChart Q e f i) : MotionGround Q e f i := by
  obtain ⟨C,rfl,rfl,rfl⟩ := h
  have g := chart_ground C
  exact ⟨g.noBox,chart_moves C,chart_reflection C,(chart_rays C).projection,g.point.sparse⟩

theorem motion_chart : MotionGround Q e f i ↔ MarkedChart Q e f i :=
  ⟨MotionGround.chart,MarkedChart.motions⟩

theorem motion_iff : MotionGround Q e f i ↔ PointGround Q e f i :=
  ⟨MotionGround.point,fun g => g.to_ground.chart.motions⟩

theorem motion_pair_iff (k j : X → X → X) : MotionPair k j ↔ PointPair k j := by
  constructor
  · rintro ⟨e,f,i,g,h⟩
    obtain ⟨C,rfl,rfl,rfl⟩ := g.chart
    exact ⟨_,_,_,g.point,(joint_secants_iff C k j).mp h⟩
  · rintro ⟨e,f,i,g,h⟩
    obtain ⟨C,rfl,rfl,rfl⟩ := g.to_ground.chart
    exact ⟨_,_,_,motion_iff.mpr g,(joint_secants_iff C k j).mpr h⟩

def MotionReturn (m : Nat) := ∃ k j, MotionPair k j ∧ Incidence k=(@orthogonal m)

theorem motion_dimension (m : Nat) : MotionReturn m ↔ m=2 := by
  simpa only [MotionReturn,Journal.PointReturn,motion_pair_iff] using Journal.point_dimension m

theorem motion_selection (c : Candidate) : Search.{u} MotionReturn c ↔ c=.complex 2 := by
  rw [NativeFourFamilySearch.only_complex]
  constructor
  · rintro ⟨m,rfl,h⟩
    exact congrArg Candidate.complex ((motion_dimension _).mp h)
  · rintro rfl
    exact ⟨2,rfl,(motion_dimension _).mpr rfl⟩

#print axioms MotionGround
#print axioms MotionPair
#print axioms PencilMoves.integer_language
#print axioms MotionGround.chart
#print axioms motion_iff
#print axioms motion_pair_iff
#print axioms motion_selection
end Concise.NativeIncidenceDiagram
