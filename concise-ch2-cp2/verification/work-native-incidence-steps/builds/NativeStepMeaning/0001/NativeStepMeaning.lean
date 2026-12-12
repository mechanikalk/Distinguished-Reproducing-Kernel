import NativeStepGround
import NativeStepLedger

/-! Every implication is valid on arbitrary points with arbitrary marks.
The last address means the earlier 35-statement equation is satisfied
and inhabited. Its role is to produce the chart from the earlier book. -/
set_option genInjectivity false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
namespace Concise.NativeIncidenceDiagram.TransferBook
open NativeClosureProof
variable {X : Type} {Q : X → X → Prop} {e f i : X}

def meaning (Q : X → X → Prop) (e f i : X) : Interpretation
  | 0 => ¬ Box Q
  | 1 => LeanPencils Q e f
  | 2 => Transversal Q e f
  | 3 => Rise Q e f
  | 4 => Shear Q e f
  | 5 => Reflection Q e f i
  | 6 => Projection Q e f
  | 7 => SparseTests Q e f i
  | 8 => Rays Q e f
  | 9 => LeanDrawings Q e f i
  | 10 => UnitSteps Q e f
  | 11 => ClusterTests Q e f i
  | 12 => IntegerSteps Q e f
  | 13 => CodeAgreement Q e f
  | 14 => PointGround Q e f i
  | 15 => MarkedChart Q e f i
  | 16 => Journal.Live Q e f i
  | _ => False

theorem basis_iff : Holds (meaning Q e f i) basis ↔ MotionGround Q e f i := by
  constructor
  · intro h
    exact ⟨h 0 (by decide),⟨h 1 (by decide),h 2 (by decide),h 3 (by decide),h 4 (by decide)⟩,
      h 5 (by decide),h 6 (by decide),h 7 (by decide)⟩
  · intro h n hn
    simp only [basis,List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h.noBox
    · exact h.moves.grid
    · exact h.moves.diagonal
    · exact h.moves.rise
    · exact h.moves.shear
    · exact h.reflection
    · exact h.projection
    · exact h.sparse

theorem sound_rules (Q : X → X → Prop) (e f i : X) : Models (meaning Q e f i) rules := by
  unfold rules
  have back : meaning Q e f i 15 → MotionGround Q e f i := MarkedChart.motions
  refine NativeIncidenceClaims.step (fun h => (back (h 15 (by decide))).noBox) ?_
  refine NativeIncidenceClaims.step (fun h => (back (h 15 (by decide))).moves.grid) ?_
  refine NativeIncidenceClaims.step (fun h => (back (h 15 (by decide))).moves.diagonal) ?_
  refine NativeIncidenceClaims.step (fun h => (back (h 15 (by decide))).moves.rise) ?_
  refine NativeIncidenceClaims.step (fun h => (back (h 15 (by decide))).moves.shear) ?_
  refine NativeIncidenceClaims.step (fun h => (back (h 15 (by decide))).reflection) ?_
  refine NativeIncidenceClaims.step (fun h => (back (h 15 (by decide))).projection) ?_
  refine NativeIncidenceClaims.step (fun h => (back (h 15 (by decide))).sparse) ?_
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
    exact a.code_arithmetic
  refine NativeIncidenceClaims.step ?_ ?_
  · intro h
    have c : ClusterTests Q e f i := h 11 (by decide)
    change PointGround Q e f i
    exact ⟨h 0 (by decide),h 1 (by decide),h 9 (by decide),h 10 (by decide),
      c.upgrade (h 1 (by decide)) (h 9 (by decide)) (h 13 (by decide))⟩
  refine NativeIncidenceClaims.step ?_ ?_
  · intro h
    have l : Journal.Live Q e f i := h 16 (by decide)
    exact (Journal.Pure.nonempty_iff.mp l 14).mpr (by decide)
  refine NativeIncidenceClaims.step ?_ ?_
  · intro h
    exact (Journal.live_point (Q:=Q) (e:=e) (f:=f) (i:=i)).mpr (h 14 (by decide))
  exact fun _ h => False.elim (List.not_mem_nil h)

theorem outside (n : Nat) (h : meaning Q e f i n) : n<17 := by
  unfold meaning at h
  split at h <;> first | contradiction | decide

theorem live_iff :
    Equation (meaning Q e f i) ∧ (∃ n, meaning Q e f i n) ↔ MotionGround Q e f i := by
  constructor
  · intro h
    exact MarkedChart.motions ((nonempty_iff.mp h 15).mpr (by decide))
  · intro h
    exact nonempty_iff.mpr (fun n => ⟨outside n,fun hn =>
      (consequence n).mp hn _ (sound_rules Q e f i) (basis_iff.mpr h)⟩)

#print axioms sound_rules
#print axioms live_iff
end Concise.NativeIncidenceDiagram.TransferBook
