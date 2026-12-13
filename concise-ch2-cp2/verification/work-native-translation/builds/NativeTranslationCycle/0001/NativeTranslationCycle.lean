import NativeTranslationFlat

/-! Two equivalent tests. Neither takes a slide, a field, an active point, or a resolution map as input. -/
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

def GeneratedTest (Q : X → X → Prop) (e f o : X) :=
  let R := Recorded Q e f
  PivotSection Q e f o ∧ UniformRow Q o ∧
    (∀ x y, KernelEdges R x y → Q x y) ∧
    ∀ z w, ConstantRow R o z → ConstantRow R o w → Same Q e z w

def TableTest (K : X → X → X → Prop) (e f o : X) :=
  let Q := KernelEdges K
  PivotSection Q e f o ∧ FlatValues K o ∧ ReflectsCells Q e f K

def HasSection (Q : X → X → Prop) := ∃ e f o, GeneratedTest Q e f o

theorem GeneratedTest.sectionTest (h : GeneratedTest Q e f o) : SectionTest Q e f o :=
  pivot_section.mp ⟨h.1,h.2.1⟩

theorem GeneratedTest.spine (h : GeneratedTest Q e f o) : Spine Q e f o :=
  h.sectionTest.spine (h.sectionTest.edge_active h.2.2.1)

theorem generated_test : GeneratedTest Q e f o ↔ OriginTest Q e f o := by
  constructor
  · intro h
    exact ⟨h.sectionTest.motion,(motion_converse h.spine).slide,h.2.2⟩
  intro h
  obtain ⟨r,u⟩ := pivot_section.mpr (section_test (origin_test.mp h).spine)
  exact ⟨r,u,h.2.2⟩

theorem TableTest.sectionTest (h : TableTest K e f o) : SectionTest (KernelEdges K) e f o :=
  pivot_section.mp ⟨h.1,flat_uniform h.2.1⟩

theorem TableTest.active (h : TableTest K e f o) : ¬ Origin (KernelEdges K) e := by
  intro z
  have m := h.sectionTest
  obtain ⟨_,g⟩ := m.column o
  obtain ⟨v,a⟩ := (h.2.2 _ _ _ g).1
  have b : K o e o := (m.one z v) ▸ a
  have r : ConstantRow K o o := fun y => (h.2.1 e y o).mp b
  exact m.origin e ⟨_,_,b,r⟩

theorem TableTest.spine (h : TableTest K e f o) : Spine (KernelEdges K) e f o :=
  h.sectionTest.spine h.active

theorem flat_origin (h : TestsItself K e f o) : FlatValues K o := by
  have seed := seed_row h.spine (generated_stable _ _ _).seed
  intro x y z
  have u := h.outputs (seed x)
  have v := h.outputs (seed y)
  exact ⟨fun a => u.2 z a ▸ v.1,fun a => v.2 z a ▸ u.1⟩

theorem table_test : TableTest K e f o ↔ TestsItself K e f o := by
  constructor
  · intro h
    exact ⟨h.sectionTest.motion,(motion_converse h.spine).slide,h.2.2⟩
  intro h
  exact ⟨(pivot_section.mpr (section_test h.spine)).1,flat_origin h,h.2.2⟩

theorem table_datum : TableTest K e f o ↔ Datum K e f o :=
  table_test.trans tests_datum

theorem has_section : HasSection Q ↔ HasOriginTest Q :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => generated_test

#print axioms GeneratedTest
#print axioms TableTest
#print axioms HasSection
#print axioms GeneratedTest.sectionTest
#print axioms GeneratedTest.spine
#print axioms generated_test
#print axioms TableTest.sectionTest
#print axioms TableTest.active
#print axioms TableTest.spine
#print axioms flat_origin
#print axioms table_test
#print axioms table_datum
#print axioms has_section
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
