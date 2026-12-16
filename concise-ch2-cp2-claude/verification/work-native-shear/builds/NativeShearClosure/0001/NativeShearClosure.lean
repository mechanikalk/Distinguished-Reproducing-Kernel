import NativeShearReading
import NativeShearEdges

/-! The local test produces the unmarked pair, independently of the choice of comparison relation. A padded relation preserves even the whole incidence and fails the second half of the test. -/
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

def ColumnState (Q : X → X → Prop) (e f o : X) (K : X → X → X → Prop) :=
  Reconstructs Q e f o K ∧ Equivalent Q (KernelEdges K) ∧
    MatchedPair K (ReverseValue Q e K) e f o ∧
    (∀ x y, (∃ q t, ColumnRead Q e f (Follow Q e) x y q t ∧
      ∀ u v, ColumnRead Q e f (Follow Q e) x y u v → u=q ∧ v=t) ∧
      ((∃ q t, ColumnRead Q e f (OtherScale Q e) x y q t) ↔ FreePair Q x y)) ∧
    ColumnRecovery Q e f o K (ColumnQ Q e f) ∧ ColumnRecovery Q e f o K (ColumnT Q e f) ∧
    ∀ A, OneColumn Q e f A → ColumnRecovery Q e f o K A

theorem column_state : ColumnState Q e f o K ↔ Reconstructs Q e f o K := by
  refine ⟨fun h => h.1,fun h => ?_⟩
  have g := h.both.1
  have j := h.under g
  refine ⟨h,g,⟨j,?_⟩,column_domains (direct_dual.mp h).1,
    column_recovery h (.inl fun _ _ _ => Iff.rfl),column_recovery h (.inr fun _ _ _ => Iff.rfl),
    fun _ => column_recovery h⟩
  exact fun x y z => (h.both.2.2 x y z).trans
    ((g.dual e false x y z).trans (j.both.2.2 x y z).symm)

theorem local_bootstrap : Replays Q e f o ↔ ColumnState Q e f o (Recorded Q e f) :=
  ⟨fun h => column_state.mpr (reconstructs_recorded.mpr ⟨h.start,fun _ _ _ => Iff.rfl⟩),
    fun h => replays_iff.mpr (direct_dual.mp h.1).1⟩

theorem unmarked_columns : AdmitsPair Q ↔ ∃ e f o, ColumnState Q e f o (Recorded Q e f) := by
  constructor
  · rintro ⟨_,_,_,_,h⟩
    exact ⟨_,_,_,local_bootstrap.mp (replays_iff.mpr (direct_dual.mp h).1)⟩
  rintro ⟨_,_,_,h⟩
  exact ⟨_,_,_,_,h.1⟩

theorem missing_condition (h : Replays Q e f o) :
    ∃ A, let K := ValueFrom Q e f A
      StablePair Q e f A ∧ FeedsBack Q e o K ∧ Equivalent Q (KernelEdges K) ∧
      ¬ Separates Q e o K ∧ ¬ Agree K (Recorded Q e f) ∧ ¬ Reconstructs Q e f o K := by
  obtain ⟨v,d,n⟩ := padded_counterexample h.start
  exact ⟨_,padded_stable h.spine,v,padded_edges h.start,d,n,fun k => n (reconstructs_recorded.mp k).2⟩

#print axioms ColumnState
#print axioms column_state
#print axioms local_bootstrap
#print axioms unmarked_columns
#print axioms missing_condition
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
