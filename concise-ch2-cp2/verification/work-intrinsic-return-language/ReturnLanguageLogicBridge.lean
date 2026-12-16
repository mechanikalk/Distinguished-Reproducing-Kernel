import ReturnLanguageLogicTable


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

/-- Every solution admits a returning table for which the original
    points, including repeated names, cover the rows in both directions. -/
theorem ptl_logic_witness (h : fc_basis Q e o) :
    ∃ (Y : Type) (T : Y → Y → Y → Prop) (G : X → Y → Prop) (E F O : Y),
      ReturnsAt T E F O ∧ Bridge Q (Links T) G ∧ G e E ∧ G o O := by
  obtain ⟨_,Y,R,G,E,F,O,g,_,de,do',st,_⟩ := ir_iff.mp (fc_iff.mp h)
  obtain ⟨r,s,_⟩ := sx_dual st
  exact ⟨Y,_,G,E,F,O,r,⟨g.left,g.right,fun dx dy => (g.edge dx dy).trans (s _ _)⟩,de,do'⟩

/-- The truth label itself has only one name, even when other
    comparisons of the original relation admit repeated names. -/
theorem ptl_logic_unit (h : fc_basis Q e o) (r : ReturnsAt T E F O)
    (g : Bridge Q (Links T) G) (de : G e E) (dx : G x U) :
    x=e ↔ AtUnit T U := by
  have p : DistinctAxis Q e := (ir_iff.mp (fc_iff.mp h)).1
  refine Iff.trans ?_ (r.source.unit_only U).symm
  constructor
  · intro eq
    subst x
    exact r.spine.axis (.inl rfl) (g.same_row dx de)
  intro eq
  subst U
  exact p (.inl rfl) (g.flip.same_row dx de)

/-- Projective idempotents and gates correspond to the actual table
    predicates for all representatives, including inputs outside the bit set. -/
theorem ptl_logic_transport (h : fc_basis Q e o) (r : ReturnsAt T E F O)
    (g : Bridge Q (Links T) G) (de : G e E) :
    (∀ {x u}, G x u → (Projective.bit Q e x ↔ AtBit T u)) ∧
    ir_carry G (Projective.both Q e) (TableConjunction T) ∧
    ir_carry G (Projective.either Q e) (TableDisjunction T) ∧
    ∀ {x z u w}, G x u → G z w →
      (Projective.bit Q e x ∧ Projective.minus Q e e x z ↔ TableNegation T u w) := by
  have p : DistinctAxis Q e := (ir_iff.mp (fc_iff.mp h)).1
  have q : DistinctAxis (Links T) E := fun h s => r.spine.axis h s
  exact ⟨fun dx => (ir_carry_bit p q g de dx).trans (ptl_table_bit r.source _).symm,
    fun dx dy dz => (ir_carry_both p q g de dx dy dz).trans (ptl_table_and r.source _ _ _).symm,
    fun dx dy dz => (ir_carry_either p q g de dx dy dz).trans (ptl_table_or r.source _ _ _).symm,
    fun dx dz => (and_congr (ir_carry_bit p q g de dx) (ir_carry_minus p q g de de dx dz)).trans
      (ptl_table_not r.source _ _).symm⟩

#print axioms ptl_logic_witness
#print axioms ptl_logic_unit
#print axioms ptl_logic_transport
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
