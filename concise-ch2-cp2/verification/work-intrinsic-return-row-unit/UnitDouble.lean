import PolarReturn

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

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}

variable {p q r s n g : X}

/-- A positive scalar is fixed by the involution. If its diagonal
    value is the unit, its square is the unit, and positivity excludes
    the negative root. -/
theorem un_rigidity (w : rw_marked Q e o f M D P)
    (r : ro_positive Q e o a) (p : ap_value Q e o a a e) : SameRow Q a e := by
  have sa := ro_self w r.1
  have ra := am_star_axis w sa
  obtain ⟨u,aa,_⟩ := am_total w ra a
  have value := ap_linear w (ap_swap w (ap_scalar w ra) sa) (am_one_right w ra) aa
  have sq := am_move w aa am_refl am_refl (ap_unique w value p)
  exact am_rev ((an_order_two w sq).resolve_right
    (fun h => r.2 (ro_proper w (ro_unit w).1 r.1 h).2))

/-- The doubled unit is an inhabited scalar row of strictly greater
    positive size. Its diagonal reading cannot give the unit. -/
theorem un_double (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e d) :
    Aligned Q e d ∧ ¬ SameRow Q d o ∧ ¬ ap_value Q e o d d e := by
  have pd := ro_rise w (ro_unit w).1 (ro_unit w) ee
  have ed : ro_less Q e o e d := ⟨e,ro_unit w,ee⟩
  exact ⟨an_sum_axis w am_unit am_unit ee,pd.2,
    fun p => ro_strict w ed (am_rev (un_rigidity w pd p))⟩

#print axioms un_rigidity
#print axioms un_double
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
