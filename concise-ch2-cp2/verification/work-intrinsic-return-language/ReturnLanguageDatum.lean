import ReturnFocusLiteral
import ReturnFocusModels
import ReturnLanguageSentence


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

/-- Kernel conversion checks the standalone formula including all six clauses. -/
theorem ptl_literal : ptl_sentence Q = fc_sentence Q := rfl

theorem ptl_datum : ptl_sentence Q ↔ ir_datum Q := fc_datum

/-- The common run can always be chosen to have length two.
    Neither injectivity of the rows nor a preselected phase is required. -/
theorem ptl_two (g : ir_base Q e o) :
    sc_cycle Q e o ↔
      (∀ x, sx_next Q (sx_quiet Q e) x ↔ Aligned Q e x) ∧ sc_repeat Q e o := by
  constructor
  · intro r
    exact ⟨ir_angular g r,(ir_shorten g r).2⟩
  rintro ⟨turn,read⟩
  refine ⟨sx_next Q (sx_quiet Q e),fun M => Chain M M,
    fun _ first step => step _ _ first,(turn e).mpr ⟨e,.inl rfl,fun _ => Iff.rfl⟩,
    fun x => (turn x).mp,?_⟩
  intro a ra
  rcases read a ra with eq|⟨M,N,m,r⟩
  · exact .inl eq
  refine .inr ⟨M,N,m,?_⟩
  intro U V u b
  apply (r U V u b).trans
  constructor
  · rintro ⟨t,i,v,et,ti,iv,row⟩
    exact ⟨t,v,et,⟨i,ti,iv⟩,row⟩
  rintro ⟨t,v,et,⟨i,ti,iv⟩,row⟩
  exact ⟨t,i,v,et,ti,iv,row⟩

theorem ptl_short : ptl_sentence Q ↔ ∃ e o, ir_base Q e o ∧
    (∀ x, sx_next Q (sx_quiet Q e) x ↔ Aligned Q e x) ∧ sc_repeat Q e o := by
  apply ptl_datum.trans
  constructor
  · rintro ⟨e,o,g,c⟩
    exact ⟨e,o,g,(ptl_two g).mp c⟩
  rintro ⟨e,o,g,r⟩
  exact ⟨e,o,g,(ptl_two g).mpr r⟩

#print axioms ptl_literal
#print axioms ptl_datum
#print axioms ptl_two
#print axioms ptl_short
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
