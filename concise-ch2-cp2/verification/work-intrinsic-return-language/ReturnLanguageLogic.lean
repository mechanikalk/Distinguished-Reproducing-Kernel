import ReturnLanguageLogicBridge
import ReturnLanguageArithmetic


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

/-- A bit is an idempotent. Its two possible values will follow
    from the incidence data. -/
def ptl_bit (Q : X → X → Prop) (e x : X) := ptl_times Q e x x x

def ptl_both (Q : X → X → Prop) (e x y z : X) :=
  ptl_bit Q e x ∧ ptl_bit Q e y ∧ ptl_times Q e x y z

/-- Read z = x + y − xy by comparing the two sums. -/
def ptl_either (Q : X → X → Prop) (e x y z : X) :=
  ptl_bit Q e x ∧ ptl_bit Q e y ∧
    ∃ a b, ptl_plus Q e x y a ∧ ptl_times Q e x y b ∧ ptl_plus Q e b z a

def ptl_not (Q : X → X → Prop) (e x z : X) :=
  ptl_bit Q e x ∧ ptl_plus Q e x z e

def ptl_implies (Q : X → X → Prop) (e x y z : X) :=
  ∃ u, ptl_not Q e x u ∧ ptl_either Q e u y z

theorem ptl_bit_iff (h : fc_basis Q e o) (x : X) :
    ptl_bit Q e x ↔ Projective.bit Q e x := ptl_mul h x x x

theorem ptl_both_iff (h : fc_basis Q e o) (x y z : X) :
    ptl_both Q e x y z ↔ Projective.both Q e x y z :=
  and_congr (ptl_bit_iff h x) (and_congr (ptl_bit_iff h y) (ptl_mul h x y z))

theorem ptl_either_iff (h : fc_basis Q e o) (x y z : X) :
    ptl_either Q e x y z ↔ Projective.either Q e x y z :=
  and_congr (ptl_bit_iff h x) (and_congr (ptl_bit_iff h y)
    (exists_congr fun a => exists_congr fun b => and_congr (ptl_add h x y a)
      (and_congr (ptl_mul h x y b) (ptl_add h b z a))))

theorem ptl_not_iff (h : fc_basis Q e o) (x z : X) :
    ptl_not Q e x z ↔ Projective.bit Q e x ∧ Projective.minus Q e e x z :=
  and_congr (ptl_bit_iff h x) (ptl_add h x z e)

/-- All four gates agree with the chart table on every representative.
    The bridge and returning chart are supplied by ptl_logic_witness. -/
theorem ptl_gates (h : fc_basis Q e o) (r : ReturnsAt T E F O)
    (g : Bridge Q (Links T) G) (de : G e E) :
    (∀ {x u}, G x u → (ptl_bit Q e x ↔ AtBit T u)) ∧
    ir_carry G (ptl_both Q e) (TableConjunction T) ∧
    ir_carry G (ptl_either Q e) (TableDisjunction T) ∧
    (∀ {x z u w}, G x u → G z w → (ptl_not Q e x z ↔ TableNegation T u w)) ∧
    ir_carry G (ptl_implies Q e) (TableImplication T) := by
  obtain ⟨bit,both,either,neg⟩ := ptl_logic_transport h r g de
  have either' : ir_carry G (ptl_either Q e) (TableDisjunction T) :=
    fun dx dy dz => (ptl_either_iff h _ _ _).trans (either dx dy dz)
  have neg' {x z u w} (dx : G x u) (dz : G z w) : ptl_not Q e x z ↔ TableNegation T u w :=
    (ptl_not_iff h _ _).trans (neg dx dz)
  refine ⟨fun dx => (ptl_bit_iff h _).trans (bit dx),
    fun dx dy dz => (ptl_both_iff h _ _ _).trans (both dx dy dz),either',neg',?_⟩
  intro x y z u v w dx dy dz
  constructor
  · rintro ⟨a,s,t⟩
    obtain ⟨b,da⟩ := g.left a
    exact ⟨b,(neg' dx da).mp s,(either' da dy dz).mp t⟩
  rintro ⟨b,s,t⟩
  obtain ⟨a,da⟩ := g.right b
  exact ⟨a,(neg' dx da).mpr s,(either' da dy dz).mpr t⟩

#print axioms ptl_bit
#print axioms ptl_both
#print axioms ptl_either
#print axioms ptl_not
#print axioms ptl_implies
#print axioms ptl_bit_iff
#print axioms ptl_both_iff
#print axioms ptl_either_iff
#print axioms ptl_not_iff
#print axioms ptl_gates
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
