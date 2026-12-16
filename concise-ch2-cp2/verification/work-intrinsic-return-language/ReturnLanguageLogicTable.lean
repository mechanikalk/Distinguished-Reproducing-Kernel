import ReturnFocusLiteral
import ReturnFocusModels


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

/-- Strip products and sums read the two projective operations in
    every chart of the same table. -/
theorem ptl_strip_mul (s : OrbitSource K e f o) (x y z : X) :
    StripProduct (Links K) e f x y z ↔ Projective.times (Links K) e x y z :=
  (s.chart_operations.1.times x y z).trans
    (s.site.2.2.incidence.projective_times s.site.2.2.moves x y z).symm

theorem ptl_strip_add (s : OrbitSource K e f o) (x y z : X) :
    StripSum (Links K) e f x y z ↔ Projective.plus (Links K) e x y z :=
  (s.chart_operations.1.plus x y z).trans
    (s.site.2.2.incidence.projective_plus s.site.2.2.moves x y z).symm

theorem ptl_strip_sub (s : OrbitSource K e f o) (x y z : X) :
    StripDifference (Links K) e f x y z ↔ Projective.minus (Links K) e x y z :=
  (s.chart_operations.1.minus x y z).trans
    (s.site.2.2.incidence.projective_plus s.site.2.2.moves y z x).symm

theorem ptl_table_bit (s : OrbitSource K e f o) (x : X) :
    AtBit K x ↔ Projective.bit (Links K) e x :=
  (s.bit_only x).trans (ptl_strip_mul s x x x)

/-- The second axis may vary in the definition of a table gate.
    Agreement on the unit is enough to remove that quantifier. -/
theorem ptl_logic_chart (s : OrbitSource K e f o) {W : X → X → Prop} {P : Prop}
    (read : ∀ {b c}, OrbitSource K e b c → (W e b ↔ P)) :
    (∃ a b c, OrbitSource K a b c ∧ W a b) ↔ P := by
  refine ⟨?_,fun h => ⟨e,f,o,s,(read s).mpr h⟩⟩
  rintro ⟨a,b,c,t,u⟩
  have eq := (s.chart_marks t).2
  subst a
  exact (read t).mp u

theorem ptl_table_and (s : OrbitSource K e f o) (x y z : X) :
    TableConjunction K x y z ↔ Projective.both (Links K) e x y z :=
  ptl_logic_chart s (W:=fun a b => StripBoth (Links K) a b x y z) fun t =>
    and_congr (ptl_strip_mul t x x x)
      (and_congr (ptl_strip_mul t y y y) (ptl_strip_mul t x y z))

theorem ptl_table_or (s : OrbitSource K e f o) (x y z : X) :
    TableDisjunction K x y z ↔ Projective.either (Links K) e x y z :=
  ptl_logic_chart s (W:=fun a b => StripEither (Links K) a b x y z) fun t =>
    and_congr (ptl_strip_mul t x x x) (and_congr (ptl_strip_mul t y y y)
      (exists_congr fun a => exists_congr fun b =>
        and_congr (ptl_strip_add t x y a)
          (and_congr (ptl_strip_mul t x y b) (ptl_strip_sub t a b z))))

theorem ptl_table_not (s : OrbitSource K e f o) (x z : X) :
    TableNegation K x z ↔
      Projective.bit (Links K) e x ∧ Projective.minus (Links K) e e x z :=
  ptl_logic_chart s (W:=fun a b => StripComplement (Links K) a b x z) fun t =>
    and_congr (ptl_strip_mul t x x x) (ptl_strip_sub t e x z)

#print axioms ptl_strip_mul
#print axioms ptl_strip_add
#print axioms ptl_strip_sub
#print axioms ptl_table_bit
#print axioms ptl_logic_chart
#print axioms ptl_table_and
#print axioms ptl_table_or
#print axioms ptl_table_not
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
