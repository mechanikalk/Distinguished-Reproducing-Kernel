import NativeTransposeCommon

/-! The reconstructed state carries the exact comparison table, the two measurement graphs, inverses and the recovery tests. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

structure TransposeState (K : X → X → X → Prop) (e f o : X) : Prop where
  test : SymmetryTest K e f o
  prior : MotionState (KernelEdges K) e f o K
  live : LiveReading K
  exact : Agree K (Rebuilt K)
  maximal : MaxStrip K
  factor : ∀ M, Transport K M → ∃ D N, Crosses K D ∧ Crosses K N ∧
    ∀ x y, SaturateRows (KernelEdges K) M x y ↔ SaturateRows (KernelEdges K) (Chain D N) x y
  direction : ∀ x y, Touches K o x y ↔ K x y o
  loops : ∀ x, LoopLabel (KernelEdges K) e f o x ↔ x=e
  extend : ∀ D, MatchesStrip K e D → ∀ b, Crosses (Dual (KernelEdges K) e b) D
  recovered : Folded (Touches K o) e f o K
  quadrance : Projects K (MotionQ (Touches K o) e f o)
  spread : Projects K (MotionT (Touches K o) e f o)
  distinct : ¬ Agree (MotionQ (Touches K o) e f o) (MotionT (Touches K o) e f o)
  exactly : ∀ A, Projects K A ↔ MotionGraph (Touches K o) e f o A
  either : ∀ A, Projects K A → Decoded (Touches K o) e f o K A
  unique : ∀ A L, Projects K A → Projects L A → Agree L (Rebuilt L) → Agree K L

theorem transpose_bootstrap : SymmetryTest K e f o ↔ TransposeState K e f o := by
  refine ⟨fun w => ?_,fun s => s.test⟩
  have t := symmetry_test.mp w
  have a : HasTranspose K := ⟨e,f,o,t⟩
  obtain ⟨l,g⟩ := fold_fixed.mp a
  have r := w.model
  exact ⟨w,transpose_state.mp t,l,g,strip_maximal.mpr a,fun _ => t.1.2.factor,w.direction,
    t.1.strip.loop,fun _ => t.1.1.complete,r.fold,r.projects.mpr (.inl fun _ _ _ => Iff.rfl),
    r.projects.mpr (.inr fun _ _ _ => Iff.rfl),r.two.2.2.1,fun _ => r.projects,
    fun _ v => r.decode (r.projects.mp v),fun _ _ u v => common_fixed u v g⟩

theorem transpose_full : TransposeState K e f o ↔ MotionState (KernelEdges K) e f o K :=
  transpose_bootstrap.symm.trans (symmetry_test.trans transpose_state)

theorem transpose_live : LiveReading K ∧ Agree K (Rebuilt K) ↔ ∃ e f o, TransposeState K e f o :=
  rebuilt_datum.trans (exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    symmetry_datum.symm.trans transpose_bootstrap)

theorem StripTest.recovery (h : StripTest K e f o) :
    TransposeState (MovementCell (KernelEdges K) e f o) e f o :=
  transpose_full.mpr ((h.restore.under h.restore.both.1).motions)

theorem MarkedCells.recovery (h : MarkedCells K e f o) :
    TransposeState (MovementCell (Touches K o) e f o) e f o :=
  transpose_full.mpr ((h.restore.under h.restore.both.1).motions)

theorem live_state (k : Projects K A) :
    ∃ e f o, TransposeState (Rebuilt K) e f o ∧ Decoded (Touches (Rebuilt K) o) e f o (Rebuilt K) A := by
  obtain ⟨_,_,_,r⟩ := transpose_live.mp ⟨project_live.mpr ⟨_,k⟩,idempotent_rebuild K⟩
  exact ⟨_,_,_,r,r.either A ((project_rebuilt A).mp k)⟩

#print axioms TransposeState
#print axioms transpose_bootstrap
#print axioms transpose_full
#print axioms transpose_live
#print axioms StripTest.recovery
#print axioms MarkedCells.recovery
#print axioms live_state
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
