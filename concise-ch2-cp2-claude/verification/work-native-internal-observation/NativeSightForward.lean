import NativeSightSite

/-! All windows give a solution. Symmetry of the raw incidence and order of multiplication follow from the common observations. -/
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
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}


variable {M N D : X → X → Prop} {h : X} {B W : X → Prop} {A : X → X → X → X → Prop}
variable {G F H : (X → X → Prop) → Prop}

theorem Reflects.expands (m : Reflects K) (w : Window K e f o) :
    Expansion (Links K) K e f o (fun t => TableReturnTo (Links K) K e f o t ∨ K e e t) :=
  expand_at (m.site w) (fun _ _ => Or.inl) m.live (rule_fixed (m.derivation w))

theorem Reflects.edges (m : Reflects K) : Equivalent (Links K) (KernelEdges K) := by
  obtain ⟨_,_,_,w⟩ := m.window
  exact (m.expands w).edges

theorem Reflects.order (m : Reflects K) (w : Window K e f o) : Abelian (Links K) e f :=
  (m.expands w).recognized_iff.mp ((m.expands w).recognizes m.admits.2.2)

theorem Reflects.observed (m : Reflects K) (w : Window K e f o) :
    Observed (Links K) K e f o :=
  expand_at (m.site w) (fun _ _ => Or.inl) m.live fun x y z =>
    (m.derivation w x y z).trans (derivation_scan (m.spine w) (m.order w) K x y z)

theorem Reflects.tests (m : Reflects K) (w : Window K e f o) : DualTests (Links K) e f o :=
  (m.observed w).tests_iff.mp ((m.observed w).recognizes m.admits.2.2)

theorem Reflects.datum (m : Reflects K) (w : Window K e f o) : Datum K e f o :=
  (m.observed w).datum ((m.observed w).recognizes m.admits.2.2)

theorem Reflects.marks (m : Reflects K) (w : Window K e f o) (v : Window K a b r) :
    o=r ∧ e=a := (founded_iff.mpr (m.datum w)).marks (founded_iff.mpr (m.datum v))

theorem Reflects.draw (m : Reflects K) (w : Window K e f o) :
    PencilOutput (Links K) K e f o :=
  pencil_output (pencil_datum.mpr (m.datum w)) m.edges (m.tests w)

theorem Reflects.all (m : Reflects K) :
    ∃ e f o, Window K e f o ∧ Datum K e f o ∧ PencilOutput (Links K) K e f o := by
  obtain ⟨_,_,_,w⟩ := m.window
  exact ⟨_,_,_,w,m.datum w,m.draw w⟩

#print axioms Reflects.expands
#print axioms Reflects.edges
#print axioms Reflects.order
#print axioms Reflects.observed
#print axioms Reflects.tests
#print axioms Reflects.datum
#print axioms Reflects.marks
#print axioms Reflects.draw
#print axioms Reflects.all
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
