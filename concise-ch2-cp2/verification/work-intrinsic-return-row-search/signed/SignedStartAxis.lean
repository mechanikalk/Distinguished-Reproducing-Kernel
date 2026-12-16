import SignedCrossRoots
import ReturnPureLaw

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

open NativeIncidencePlane (Times)
open PencilMoves (zero_axis)
open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open EdgeTest Positive ScriptSign ReversalAxis

/-- On an existing start, paired motions are among the parallel maps
    fixing the origin. Their commutation is already part of the test. -/
theorem hs_start_order (st : Start Q e f o) : hs_pair_order Q := by
  intro H G A B x a b c d h m xa ab xc cd
  have p := st.1.spine
  exact st.2.1 o p.origin A H (sc_parallel p m) (sc_parallel p h)
    (sc_fixed p m) (sc_fixed p h) x c a b d xc xa ab cd

/-- The crossing condition on an arbitrary start is precisely the
    square condition at the original mark, in its own multiplication. -/
theorem hs_start_roots (st : Start Q e f o) :
    hs_axis_closure Q e ↔ cor_roots Q e f := by
  have p := st.1.spine
  have sym : ∀ x y, Q x y → Q y x := fun _ _ => p.symmetric
  constructor
  · intro closed a ra
    rcases hs_order_roots sym p.origin (hs_start_order st)
      (pure_axis_outside st) p.unit closed a (rw_align ra) with blank|⟨H,G,i,m,ei,ia⟩
    · obtain rfl := p.pin blank
      exact ⟨_,p.times_zero_left (zero_axis p.origin)⟩
    exact ⟨i,sc_product p m ei ((p.aligned_axis i).mp (m.1.aligned ei)) ia⟩
  intro roots
  apply hs_roots_close sym
  intro a al
  have ra := (p.aligned_axis a).mp al
  rcases p.split ra with blank|live
  · exact .inl blank
  obtain ⟨i,ii⟩ := roots a ra
  have ri := (product_axes ii).1
  obtain ⟨b,g⟩ := pure_axis_pair st ri (Temperature.live_right p ii live)
  exact .inr ⟨_,_,i,g,RightScale.axis p (p.unit_left ri),RightScale.axis p ii⟩

theorem hs_start_law (st : Start Q e f o) :
    hs_axis_closure Q e ↔ rf_law Q e o :=
  (hs_start_roots st).trans (pure_law_iff st).symm

#print axioms hs_start_order
#print axioms hs_start_roots
#print axioms hs_start_law
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
