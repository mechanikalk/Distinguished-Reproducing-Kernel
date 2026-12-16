import NativeLocalRows
import NativeLocalFork

/-! Work with the incidence rows that actually occur. No separation,
dimension bound or rectangle exclusion enters the row construction. -/
set_option genInjectivity false
set_option maxHeartbeats 3000000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (ChartMap Grid)
open NativeSelection (Vec vec vec_ext overlap_two)
open NativeCauchyScalars (imag)
open NativeCompletedScalarAlgebra
open NativeReturnObservations (overlap_star)
open NativeRelationSelection (orthogonal)
variable {X : Type} {Q : X → X → Prop} {e f i : X}

structure LocalData (Q : X → X → Prop) (e f i : X) : Prop where
  moves : PencilMoves Q e f
  reflection : Reflection Q e f i
  projection : Projection Q e f
  sparse : SparseTests Q e f i

abbrev Rows (Q : X → X → Prop) := {p : X → Prop // ∃ x, Q x=p}
def row (Q : X → X → Prop) (x : X) : Rows Q := ⟨Q x,x,rfl⟩

def RowRelation (Q : X → X → Prop) (u v : Rows Q) := ∃ y, row Q y=v ∧ u.val y

theorem row_eq {x y : X} : row Q x=row Q y ↔ ∀ z, Q x z ↔ Q y z :=
  ⟨fun he z => iff_of_eq (congrFun (congrArg Subtype.val he) z),
    fun h => Subtype.ext (funext (fun z => propext (h z)))⟩

namespace LocalData
variable (h : LocalData Q e f i)
include h

theorem labeled :
    ∃ G : Vec 2 → X → Prop, (∀ v, ∃ x, G v x) ∧ (∀ x, ∃ v, G v x) ∧
      G (vec 1 0) e ∧ G (vec 0 1) f ∧ G (vec imag 0) i ∧
      ∀ {v w x y}, G v x → G w y →
        (row Q x=row Q y ↔ v=w) ∧ (Q x y ↔ orthogonal v w) := by
  obtain ⟨s,a,hi⟩ := h.moves.local_axis h.reflection h.projection h.sparse
  let p := h.moves.grid
  refine ⟨fun v x => Grid Q e f (s (v 0)) (s (v 1)) x,fun _ => a.make _ _,?_,?_,?_,?_,?_⟩
  · intro x
    obtain ⟨_,_,hx⟩ := p.cover x
    obtain ⟨u,rfl⟩ := a.spans _ hx.1
    obtain ⟨v,rfl⟩ := a.spans _ hx.2.1
    exact ⟨vec u v,hx⟩
  · exact a.one ▸ p.axis a 1
  · change Grid Q e f (s 0) (s 1) f
    rw [a.one]
    exact (h.moves.full_rays h.reflection h.projection).mark _ a.zero
  · exact hi ▸ p.axis a imag
  · intro v w x y hx hy
    constructor
    · exact (row_eq.trans (p.same_rows h.projection a hx hy)).trans
        ⟨fun t => vec_ext _ _ t.1 t.2,fun t => ⟨congrFun t 0,congrFun t 1⟩⟩
    · unfold orthogonal
      rw [overlap_two]
      exact p.exact_grid h.projection a hx hy

theorem reverse {x y : X} (hx : Q x y) : Q y x := by
  obtain ⟨_,_,cover,_,_,_,test⟩ := h.labeled
  obtain ⟨_,ha⟩ := cover x
  obtain ⟨_,hb⟩ := cover y
  have hs := congrArg star ((test ha hb).2.mp hx)
  rw [star_add,star_one,overlap_star,star_zero] at hs
  exact (test hb ha).2.mpr hs

theorem row_incidence (x y : X) : RowRelation Q (row Q x) (row Q y) ↔ Q x y := by
  refine ⟨?_,fun he => ⟨y,rfl,he⟩⟩
  rintro ⟨z,hz,he⟩
  exact h.reverse ((row_eq.mp hz x).mp (h.reverse he))

theorem row_chart : MarkedChart (RowRelation Q) (row Q e) (row Q f) (row Q i) := by
  obtain ⟨G,make,cover,he,hf,hi,test⟩ := h.labeled
  let pt (v) := Classical.choose (make v)
  have spec (v) : G v (pt v) := Classical.choose_spec (make v)
  have unique {v x} (hx : G v x) := (test (spec v) hx).1.mpr rfl
  let C : ChartMap (RowRelation Q) := {
    atPoint := fun v => row Q (pt v)
    onto := fun u => by
      obtain ⟨_,x,rfl⟩ := u
      obtain ⟨v,hv⟩ := cover x
      exact ⟨v 0,v 1,(test (spec _) hv).1.mpr (vec_ext _ _ rfl rfl)⟩
    inj := fun eq => (test (spec _) (spec _)).1.mp eq
    incidence := fun v w => (h.row_incidence _ _).trans (test (spec v) (spec w)).2 }
  exact ⟨C,unique he,unique hf,unique hi⟩

theorem row_joint : TransferBook.Joint (RowRelation Q) (row Q e) (row Q f) (row Q i) :=
  TransferBook.joint_chart.mpr h.row_chart

theorem no_box (sep : RowSeparation Q) : ¬ Box Q := by
  rintro ⟨x,y,z,w,hxy,hzw,a,b,c,d⟩
  obtain ⟨C,_⟩ := h.row_chart
  exact (chart_ground C).noBox ⟨_,_,_,_,
    fun eq => sep x y hxy (row_eq.mp eq) ⟨z,a⟩,
    fun eq => sep z w hzw (row_eq.mp eq) ⟨x,h.reverse a⟩,
    (h.row_incidence _ _).mpr a,(h.row_incidence _ _).mpr b,
    (h.row_incidence _ _).mpr c,(h.row_incidence _ _).mpr d⟩

theorem separation_iff : RowSeparation Q ↔ ¬ Box Q := by
  refine ⟨h.no_box,fun hb => ?_⟩
  obtain ⟨C,_⟩ := MotionGround.chart ⟨hb,h.moves,h.reflection,h.projection,h.sparse⟩
  exact chart_separation C

end LocalData

def LocalGround (Q : X → X → Prop) (e f i : X) := RowSeparation Q ∧ LocalData Q e f i

theorem local_motion : LocalGround Q e f i ↔ MotionGround Q e f i := by
  constructor
  · rintro ⟨s,h⟩
    exact ⟨h.no_box s,h.moves,h.reflection,h.projection,h.sparse⟩
  · intro h
    obtain ⟨C,_⟩ := h.chart
    exact ⟨chart_separation C,h.moves,h.reflection,h.projection,h.sparse⟩

theorem local_chart : LocalGround Q e f i ↔ MarkedChart Q e f i :=
  local_motion.trans motion_chart

#print axioms LocalData.labeled
#print axioms LocalData.row_joint
#print axioms LocalData.separation_iff
#print axioms local_chart
end Concise.NativeIncidenceDiagram
