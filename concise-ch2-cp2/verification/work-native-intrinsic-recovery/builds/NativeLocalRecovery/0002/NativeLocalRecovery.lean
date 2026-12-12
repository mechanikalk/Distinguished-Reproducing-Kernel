import NativeLocalMeaning
import NativeLocalQueries
import NativeLocalRigidity

/-! Verify the rules on arbitrary relations. Recover the earlier
geometry as a consequence, with the same marks throughout. -/
set_option genInjectivity false
set_option maxHeartbeats 4400000
set_option maxRecDepth 10000
namespace Concise.NativeIncidenceDiagram.LocalBook
open NativeClosureProof
variable {X : Type} {Q : X → X → Prop} {e f i : X}

theorem basis_iff : Holds (meaning Q e f i) basis ↔ LocalGround Q e f i := by
  constructor
  · intro h
    exact ⟨h 0 (by decide),⟨h 1 (by decide),h 2 (by decide),h 3 (by decide),h 4 (by decide)⟩,
      h 5 (by decide),h 6 (by decide),h 7 (by decide)⟩
  · rintro ⟨s,h⟩ n hn
    unfold basis at hn
    repeat' (cases hn <;> first
      | exact s
      | exact h.moves.grid
      | exact h.moves.diagonal
      | exact h.moves.rise
      | exact h.moves.shear
      | exact h.reflection
      | exact h.projection
      | exact h.sparse
      | rename_i hn)

theorem sound_rules (Q : X → X → Prop) (e f i : X) : Models (meaning Q e f i) rules := by
  have back : meaning Q e f i 16 → LocalGround Q e f i :=
    fun t => local_motion.mpr (motion_iff.mpr t)
  unfold rules
  refine NativeIncidenceClaims.step (fun h => (back (h 16 (by decide))).1) ?_
  refine NativeIncidenceClaims.step (fun h => (back (h 16 (by decide))).2.moves.grid) ?_
  refine NativeIncidenceClaims.step (fun h => (back (h 16 (by decide))).2.moves.diagonal) ?_
  refine NativeIncidenceClaims.step (fun h => (back (h 16 (by decide))).2.moves.rise) ?_
  refine NativeIncidenceClaims.step (fun h => (back (h 16 (by decide))).2.moves.shear) ?_
  refine NativeIncidenceClaims.step (fun h => (back (h 16 (by decide))).2.reflection) ?_
  refine NativeIncidenceClaims.step (fun h => (back (h 16 (by decide))).2.projection) ?_
  refine NativeIncidenceClaims.step (fun h => (back (h 16 (by decide))).2.sparse) ?_
  have mv : meaning Q e f i 1 → meaning Q e f i 2 → meaning Q e f i 3 →
      meaning Q e f i 4 → PencilMoves Q e f := PencilMoves.mk
  refine NativeIncidenceClaims.step ?_ ?_
  · intro h
    exact (mv (h 1 (by decide)) (h 2 (by decide)) (h 3 (by decide)) (h 4 (by decide))).full_rays
      (i:=i) (h 5 (by decide)) (h 6 (by decide))
  refine NativeIncidenceClaims.step ?_ ?_
  · intro h
    exact (mv (h 1 (by decide)) (h 2 (by decide)) (h 3 (by decide)) (h 4 (by decide))).drawings
      (i:=i) (h 5 (by decide)) (h 8 (by decide))
  refine NativeIncidenceClaims.step ?_ ?_
  · intro h
    exact (mv (h 1 (by decide)) (h 2 (by decide)) (h 3 (by decide)) (h 4 (by decide))).units
      (i:=i) (h 5 (by decide)) (h 8 (by decide))
  refine NativeIncidenceClaims.step ?_ ?_
  · intro h
    have s : SparseTests Q e f i := h 7 (by decide)
    exact s.clusters (mv (h 1 (by decide)) (h 2 (by decide)) (h 3 (by decide)) (h 4 (by decide)))
      (h 5 (by decide)) (h 9 (by decide)) (h 10 (by decide))
  refine NativeIncidenceClaims.step ?_ ?_
  · intro h
    have c : ClusterTests Q e f i := h 11 (by decide)
    exact c.integers (h 1 (by decide)) (h 9 (by decide)) (h 10 (by decide))
  refine NativeIncidenceClaims.step ?_ ?_
  · intro h
    have a : IntegerSteps Q e f := h 12 (by decide)
    have c : ClusterTests Q e f i := h 11 (by decide)
    exact c.upgrade (h 1 (by decide)) (h 9 (by decide)) a.code_arithmetic
  refine NativeIncidenceClaims.step ?_ ?_
  · intro h
    have g : LocalGround Q e f i := basis_iff.mp h
    exact g.2.no_box g.1
  refine NativeIncidenceClaims.step ?_ ?_
  · intro h
    exact (mv (h 1 (by decide)) (h 2 (by decide)) (h 3 (by decide)) (h 4 (by decide))).fork
      (i:=i) (h 5 (by decide))
  refine NativeIncidenceClaims.step ?_ ?_
  · intro h
    change PointGround Q e f i
    exact ⟨h 14 (by decide),h 1 (by decide),h 9 (by decide),h 10 (by decide),h 13 (by decide)⟩
  exact fun _ h => False.elim (List.not_mem_nil h)

theorem outside (n : Nat) (h : meaning Q e f i n) : n<17 := by
  unfold meaning at h
  split at h <;> first | contradiction | decide

theorem repairs_ground : Repairs Q e f i ↔ LocalGround Q e f i := by
  refine ⟨Repairs.ground,fun h => repairs_full.mpr (fun n => ⟨outside n,?_⟩)⟩
  exact fun hn => (consequence n).mp hn _ (sound_rules _ _ _ _) (basis_iff.mpr h)

theorem delete_iff : LocalCheck.Delete rules (meaning Q e f i) ↔ Repairs Q e f i := by
  exact ⟨fun h => repairs_equation.mpr (certified_iff.mp ⟨sound_rules _ _ _ _,h⟩),
    fun h => (certified_iff.mpr (repairs_equation.mp h)).2⟩

theorem repairs_chart : Repairs Q e f i ↔ MarkedChart Q e f i :=
  repairs_ground.trans local_chart

theorem repairs_joint : Repairs Q e f i ↔ TransferBook.Joint Q e f i :=
  repairs_chart.trans TransferBook.joint_chart.symm

theorem repairs_rigid (h : LocalData Q e f i) :
    Repairs Q e f i ↔ MarkedRigidity Q e f i :=
  repairs_ground.trans ⟨fun t => h.rigidity_iff.mpr t.1,fun t => ⟨h.rigidity_iff.mp t,h⟩⟩

theorem on_rows (h : LocalData Q e f i) :
    Repairs (RowRelation Q) (row Q e) (row Q f) (row Q i) :=
  repairs_chart.mpr h.row_chart

theorem separate_tests :
    (∃ (Y : Type) (P : Y → Y → Prop) (e f i : Y),
      LocalData P e f i ∧ ¬ Repairs P e f i ∧
      Repairs (RowRelation P) (row P e) (row P f) (row P i)) ∧
    (RowSeparation (@Ne (Bool × Bool)) ∧ Box (@Ne (Bool × Bool))) := by
  obtain ⟨Y,P,a,b,c,_,m,p,r,t,_,_,_,_,_,s,_⟩ := Clone.counterexample
  have g : LocalData P a b c := ⟨m,r,p,t⟩
  exact ⟨⟨Y,P,a,b,c,g,fun h => s h.ground.1,on_rows g⟩,separated_box⟩

#print axioms sound_rules
#print axioms repairs_ground
#print axioms delete_iff
#print axioms repairs_chart
#print axioms on_rows
#print axioms separate_tests
end Concise.NativeIncidenceDiagram.LocalBook
