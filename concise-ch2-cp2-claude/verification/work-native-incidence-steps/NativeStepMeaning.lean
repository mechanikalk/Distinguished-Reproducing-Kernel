import NativeStepGround
import NativeStepLedger

/-! Every implication is valid on arbitrary points with arbitrary marks.
Address 16 means the earlier 35-statement equation is satisfied
and inhabited. Its role is to produce the chart from the earlier book.
Address 17 gives radial reversal its own support obligation. -/
set_option genInjectivity false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
namespace Concise.NativeIncidenceDiagram.TransferBook
open NativeClosureProof
variable {X : Type} {Q : X → X → Prop} {e f i : X}

open NativeIncidencePlane (Grid Origin Radial AddPoint)

/-- Separate reversal from the grid conditions to give this implication
its own proof obligation in the system of simultaneous equations. -/
def RadialSymmetry (Q : X → X → Prop) (e : X) :=
  ∀ x a, Radial Q e a → Q x a → Q a x

structure GridTests (Q : X → X → Prop) (e f : X) : Prop where
  cover : ∀ x, ∃ a b, Grid Q e f a b x
  strip : ∀ a o x, Origin Q o → Grid Q e f a o x → x=a
  swap : ∀ a b c d x y u v, Grid Q e f a b x → Grid Q e f c d y →
    Grid Q e f b a u → Grid Q e f d c v →
    (Origin Q b ∨ Origin Q c ∨ Origin Q d) → Q x y → Q u v
  lines : ∀ y x z w u v a, (Radial Q e x ∨ Radial Q e z) → Q x y → Q z y →
    AddPoint Q e f x w z → Scale Q e f a w u → AddPoint Q e f x u v → Q v y

theorem decompose (p : LeanPencils Q e f) : GridTests Q e f :=
  ⟨p.cover,p.strip,p.swap,p.lines⟩

theorem assemble (p : GridTests Q e f) (s : RadialSymmetry Q e) : LeanPencils Q e f :=
  ⟨p.cover,p.strip,s,p.swap,p.lines⟩

def meaning (Q : X → X → Prop) (e f i : X) : Interpretation
  | 0 => ¬ Box Q
  | 1 => GridTests Q e f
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
  | 17 => RadialSymmetry Q e
  | _ => False

theorem basis_iff : Holds (meaning Q e f i) basis ↔ MotionGround Q e f i := by
  constructor
  · intro h
    exact ⟨h 0 (by decide),⟨assemble (h 1 (by decide)) (h 17 (by decide)),h 2 (by decide),h 3 (by decide),h 4 (by decide)⟩,
      h 5 (by decide),h 6 (by decide),h 7 (by decide)⟩
  · intro h n hn
    simp only [basis,List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h.noBox
    · exact decompose h.moves.grid
    · exact h.moves.diagonal
    · exact h.moves.rise
    · exact h.moves.shear
    · exact h.reflection
    · exact h.projection
    · exact h.sparse
    · exact h.moves.grid.reverse

theorem sound_rules (Q : X → X → Prop) (e f i : X) : Models (meaning Q e f i) rules := by
  unfold rules
  have back : meaning Q e f i 15 → MotionGround Q e f i := MarkedChart.motions
  refine NativeIncidenceClaims.step (fun h => (back (h 15 (by decide))).noBox) ?_
  refine NativeIncidenceClaims.step (fun h => decompose (back (h 15 (by decide))).moves.grid) ?_
  refine NativeIncidenceClaims.step (fun h => (back (h 15 (by decide))).moves.diagonal) ?_
  refine NativeIncidenceClaims.step (fun h => (back (h 15 (by decide))).moves.rise) ?_
  refine NativeIncidenceClaims.step (fun h => (back (h 15 (by decide))).moves.shear) ?_
  refine NativeIncidenceClaims.step (fun h => (back (h 15 (by decide))).reflection) ?_
  refine NativeIncidenceClaims.step (fun h => (back (h 15 (by decide))).projection) ?_
  refine NativeIncidenceClaims.step (fun h => (back (h 15 (by decide))).sparse) ?_
  have grid : meaning Q e f i 1 → meaning Q e f i 17 → LeanPencils Q e f := assemble
  have mv : LeanPencils Q e f → meaning Q e f i 2 → meaning Q e f i 3 →
      meaning Q e f i 4 → PencilMoves Q e f := PencilMoves.mk
  refine NativeIncidenceClaims.step ?_ ?_
  · intro h
    exact (mv (grid (h 1 (by decide)) (h 17 (by decide))) (h 2 (by decide)) (h 3 (by decide)) (h 4 (by decide))).full_rays
      (i:=i) (h 5 (by decide)) (h 6 (by decide))
  refine NativeIncidenceClaims.step ?_ ?_
  · intro h
    exact (mv (grid (h 1 (by decide)) (h 17 (by decide))) (h 2 (by decide)) (h 3 (by decide)) (h 4 (by decide))).drawings
      (i:=i) (h 5 (by decide)) (h 8 (by decide))
  refine NativeIncidenceClaims.step ?_ ?_
  · intro h
    exact (mv (grid (h 1 (by decide)) (h 17 (by decide))) (h 2 (by decide)) (h 3 (by decide)) (h 4 (by decide))).units
      (i:=i) (h 5 (by decide)) (h 8 (by decide))
  refine NativeIncidenceClaims.step ?_ ?_
  · intro h
    have s : SparseTests Q e f i := h 7 (by decide)
    exact s.clusters (mv (grid (h 1 (by decide)) (h 17 (by decide))) (h 2 (by decide)) (h 3 (by decide)) (h 4 (by decide)))
      (h 5 (by decide)) (h 9 (by decide)) (h 10 (by decide))
  refine NativeIncidenceClaims.step ?_ ?_
  · intro h
    have c : ClusterTests Q e f i := h 11 (by decide)
    exact c.integers (grid (h 1 (by decide)) (h 17 (by decide))) (h 9 (by decide)) (h 10 (by decide))
  refine NativeIncidenceClaims.step ?_ ?_
  · intro h
    have a : IntegerSteps Q e f := h 12 (by decide)
    exact a.code_arithmetic
  refine NativeIncidenceClaims.step ?_ ?_
  · intro h
    have c : ClusterTests Q e f i := h 11 (by decide)
    change PointGround Q e f i
    have g := grid (h 1 (by decide)) (h 17 (by decide))
    exact ⟨h 0 (by decide),g,h 9 (by decide),h 10 (by decide),
      c.upgrade g (h 9 (by decide)) (h 13 (by decide))⟩
  refine NativeIncidenceClaims.step ?_ ?_
  · intro h
    have l : Journal.Live Q e f i := h 16 (by decide)
    exact (Journal.Pure.nonempty_iff.mp l 14).mpr (by decide)
  refine NativeIncidenceClaims.step ?_ ?_
  · intro h
    exact (Journal.live_point (Q:=Q) (e:=e) (f:=f) (i:=i)).mpr (h 14 (by decide))
  refine NativeIncidenceClaims.step (fun h => (back (h 15 (by decide))).moves.grid.reverse) ?_
  exact fun _ h => False.elim (List.not_mem_nil h)

theorem outside (n : Nat) (h : meaning Q e f i n) : n<18 := by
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
