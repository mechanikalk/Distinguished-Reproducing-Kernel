import NativeRechartPartner

/-! A marked table is tested on the origin row and on pole returns in the pivot column. The full recording rule has no admissibility or equality test in its definition. -/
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

def ChartRecord (K : X → X → X → Prop) (e f o : X) :=
  ChartVolume (Touches K o) e f o

def ChartMarks (K : X → X → X → Prop) (e f o : X) :=
  Origin (Touches K o) o ∧ DistinctRows K ∧ CellMotions K e f o ∧
    Distinguished (Touches K o) e f o ∧ (∀ y, ∃ z, K o y z) ∧
    ∀ z w, K o o z → K o o w → z=w

def ChartStrip (K : X → X → X → Prop) (e f o : X) :=
  ChartMarks K e f o ∧ (∀ y z, K o y z ↔ ChartRecord K e f o o y z) ∧
    ∀ a, Radial (Touches K o) e a → ChartRecord K e f o a e o → K a e o

def ChartFixed (K : X → X → X → Prop) (e f o : X) :=
  ChartMarks K e f o ∧ Agree K (ChartRecord K e f o)

theorem ChartMarks.base (g : ChartMarks K e f o) : ChartBase (Touches K o) e f o :=
  let v := g.2.2.1.moves g.2.1
  ⟨g.1,fun t => t.swap,v.2.1,v.2.2,g.2.2.2.1⟩

theorem ChartFixed.strip (g : ChartFixed K e f o) : ChartStrip K e f o :=
  ⟨g.1,g.2 o,fun _ _ => (g.2 _ _ _).mpr⟩

theorem ChartStrip.sample (g : ChartStrip K e f o) : ChartSample (Touches K o) e f o := by
  obtain ⟨m,c,v⟩ := g
  refine ⟨m.base,?_,fun y h => m.1 y (.inl ((c _ _).mpr h)),fun _ r h => .inl (v _ r h)⟩
  intro y
  obtain ⟨_,s⟩ := m.2.2.2.2.1 y
  exact ⟨_,(c _ _).mp s⟩

theorem ChartStrip.test (g : ChartStrip K e f o) : ChartTest (Touches K o) e f o := by
  have p := g.sample.spine
  refine ⟨g.sample,?_⟩
  intro a z _ k w
  have b := chart_seed p (generated_stable _ _ _).seed o
  have eq := g.1.2.2.2.2.2 z e ((g.2.1 _ _).mpr (w o)) ((g.2.1 _ _).mpr b)
  exact eq.symm ▸ k

theorem ChartStrip.model (g : ChartStrip K e f o) :
    Reconstructs (Touches K o) e f o (ChartRecord K e f o) := chart_model g.test.start

theorem ChartFixed.model (w : ChartFixed K e f o) :
    Reconstructs (Touches K o) e f o K := w.strip.model.replace w.2

theorem chart_fixed : ChartFixed K e f o ↔ SymmetryTest K e f o := by
  refine ⟨fun w => symmetry_test.mpr (transpose_model.mpr (w.model.under w.model.both.1)),fun w => ?_⟩
  obtain ⟨g,t⟩ := w
  have m := (symmetry_test.mp ⟨g,t⟩).1.1
  exact ⟨⟨g.2.1,g.2.2.1,g.2.2.2.1,g.2.2.2.2.1,t o,fun _ _ => m.determined⟩,
    (chart_iff.mpr (SymmetryTest.model ⟨g,t⟩)).2⟩

theorem chart_datum : ChartFixed K e f o ↔ Datum K e f o :=
  chart_fixed.trans symmetry_datum

#print axioms ChartRecord
#print axioms ChartMarks
#print axioms ChartStrip
#print axioms ChartFixed
#print axioms ChartMarks.base
#print axioms ChartFixed.strip
#print axioms ChartStrip.sample
#print axioms ChartStrip.test
#print axioms ChartStrip.model
#print axioms ChartFixed.model
#print axioms chart_fixed
#print axioms chart_datum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
