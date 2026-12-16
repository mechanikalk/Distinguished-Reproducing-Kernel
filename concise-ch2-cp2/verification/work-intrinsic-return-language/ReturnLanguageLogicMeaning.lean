import ReturnLanguageLogic


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

variable {Y : Type} {T : Y → Y → Y → Prop} {G : X → Y → Prop}
variable {E F O U V W : Y}

/-- The two idempotents on the original relation are exactly the
    origin and unit. This conclusion uses no global separation premise. -/
theorem ptl_values (h : fc_basis Q e o) (x : X) :
    ptl_bit Q e x ↔ x=o ∨ x=e := by
  obtain ⟨Y,T,G,E,F,O,r,g,de,_⟩ := ptl_logic_witness h
  obtain ⟨u,dx⟩ := g.left x
  have zero := (fc_iff.mp h).1.2.1
  have pin : DistinctAxis Q e := (ir_iff.mp (fc_iff.mp h)).1
  have id : Origin Q x ↔ x=o := by
    refine ⟨fun a => pin (zero_axis zero) ?_,fun eq => eq.symm ▸ zero⟩
    exact fun t => ⟨fun k => (a t k).elim,fun k => (zero t k).elim⟩
  exact ((ptl_gates h r g de).1 dx).trans
    (or_congr ((g.origin dx).symm.trans id) (ptl_logic_unit h r g de dx).symm)

theorem ptl_reads (h : fc_basis Q e o) (r : ReturnsAt T E F O)
    (g : Bridge Q (Links T) G) (de : G e E) (dx : G x U) (P : Prop) :
    ptl_bit Q e x ∧ (P ↔ x=e) ↔ ReadsBit T P U :=
  and_congr ((ptl_gates h r g de).1 dx) ⟨fun k => k.trans (ptl_logic_unit h r g de dx),
    fun k => k.trans (ptl_logic_unit h r g de dx).symm⟩

/-- A bit for an arbitrary proposition requires a proof of P or
    a proof of its negation. -/
theorem ptl_readable (h : fc_basis Q e o) (P : Prop) :
    (∃ x, ptl_bit Q e x ∧ (P ↔ x=e)) ↔ P ∨ ¬ P := by
  obtain ⟨Y,T,G,E,F,O,r,g,de,_⟩ := ptl_logic_witness h
  refine Iff.trans ?_ (r.source.readable P)
  constructor
  · rintro ⟨x,k⟩
    obtain ⟨u,dx⟩ := g.left x
    exact ⟨u,(ptl_reads h r g de dx P).mp k⟩
  rintro ⟨u,k⟩
  obtain ⟨x,dx⟩ := g.right u
  exact ⟨x,(ptl_reads h r g de dx P).mpr k⟩

/-- Meaning of the point gates on represented propositions. -/
theorem ptl_connectives (h : fc_basis Q e o) {P R : Prop}
    (a : ptl_bit Q e x ∧ (P ↔ x=e)) (b : ptl_bit Q e y ∧ (R ↔ y=e)) (z : X) :
    (ptl_both Q e x y z ↔ ptl_bit Q e z ∧ (P ∧ R ↔ z=e)) ∧
    (ptl_either Q e x y z ↔ ptl_bit Q e z ∧ (P ∨ R ↔ z=e)) ∧
    (ptl_not Q e x z ↔ ptl_bit Q e z ∧ (¬ P ↔ z=e)) ∧
    (ptl_implies Q e x y z ↔ ptl_bit Q e z ∧ ((P → R) ↔ z=e)) := by
  obtain ⟨Y,T,G,E,F,O,r,g,de,_⟩ := ptl_logic_witness h
  obtain ⟨u,dx⟩ := g.left x
  obtain ⟨v,dy⟩ := g.left y
  obtain ⟨w,dz⟩ := g.left z
  have p := (ptl_reads h r g de dx P).mp a
  have q := (ptl_reads h r g de dy R).mp b
  obtain ⟨_,both,either,neg,imp⟩ := ptl_gates h r g de
  obtain ⟨left,right⟩ := r.source.read_binary p q w
  exact ⟨((both dx dy dz).trans left).trans (ptl_reads h r g de dz _).symm,
    ((either dx dy dz).trans right).trans (ptl_reads h r g de dz _).symm,
    ((neg dx dz).trans (r.source.read_negation p w)).trans (ptl_reads h r g de dz _).symm,
    ((imp dx dy dz).trans (r.source.read_implication p q w)).trans (ptl_reads h r g de dz _).symm⟩

#print axioms ptl_values
#print axioms ptl_reads
#print axioms ptl_readable
#print axioms ptl_connectives
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
