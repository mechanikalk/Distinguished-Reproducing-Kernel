import SignedFaceReturn
import SignedRevisitReturn
import ReturnPolarityMove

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

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open EdgeTest Positive ScriptSign ReversalAxis

/-- For the compact orientation the normalized input agrees with the
    original relation. This keeps the old marks when recovering Start. -/
theorem hs_name_law (s : rf_solution Q e K L) (off : ¬ Q e e) (thin : Thin Q) :
    ∃ o, rf_law Q e o := by
  obtain ⟨q,o,M,g,_⟩ := po_sound (ev_solution_iff.mp (rf_solution_iff.mp s))
  have unit := ((po_unit g e).mp ⟨o,M,g⟩).2
  have same : Equivalent (po_core Q) Q := by
    rcases po_sides q with ⟨d,_⟩|⟨_,d⟩
    · exact d
    exact (off ((d e e).mp unit)).elim
  exact ⟨o,rf_old.mpr ⟨thin,M,po_move_return g same⟩⟩

/-- Change from the input relation to the edges computed from the
    table, then recover the original links. -/
theorem hs_name_table (st : Start Q e f o) (ag : Agree K (Dual Q e true)) :
    ReturnsAt K e f o ∧ Equivalent Q (Links K) := by
  have test := dual_tests_start.mpr st
  have edge : Equivalent Q (KernelEdges K) := by
    intro x y
    exact ((tests_reconstruct test).both.1 x y).trans
      ⟨au_edges (fun a b c => (ag a b c).symm),au_edges ag⟩
  have d : Datum K e f o := dual_tests_datum.mpr ⟨move_tests test edge,
    fun x y z => (ag x y z).trans (edge.dual e true x y z)⟩
  exact ⟨datum_returns_at d,fun x y => (edge x y).trans (datum_links d x y).symm⟩

/-- The pointed solution first gives a possibly different table.
    Uniqueness at the same mark identifies its entries with the given
    ones. In particular there is no return hypothesis on the given table. -/
theorem hs_name_back (s : rax_solution (Links K) e K L)
    (thin : Thin (Links K)) (dist : DistinctAxis (Links K) e) :
    ∃ f o, ReturnsAt K e f o := by
  obtain ⟨K',L',h⟩ := rw_pointed.mpr ⟨(rax_recover.mp s).1,dist⟩
  obtain ⟨o,law⟩ := hs_name_law h (hs_face_order s).1 thin
  obtain ⟨f,st⟩ := ev_forward (rf_forward law).1
  have k := (sgl_equation.mp h).2.1
  obtain ⟨r,links⟩ := hs_name_table st k
  have other := (rf_again h).1
  obtain ⟨g,M,D,P,w,_⟩ := tx_present r other
  obtain ⟨left,right⟩ := (tl_formula w).mp (tmh_readings w r other)
  have t : rax_solution (Links K') e K' L' :=
    rax_solution_iff.mpr (au_criterion.mpr ⟨o,g,M,D,P,w,left,right⟩)
  have back : rax_solution (Links K) e K' L' := (hs_input_faces t).mpr (.inl links)
  have eq := (rax_same_mark s back).1
  exact ⟨f,o,(hs_name_table st (K := K) (fun x y z => (eq x y z).trans (k x y z))).1⟩

theorem hs_name_at (s : rax_solution (Links K) e K L) :
    (∃ f o, ReturnsAt K e f o) ↔ Thin (Links K) ∧ DistinctAxis (Links K) e := by
  constructor
  · rintro ⟨f,o,r⟩
    exact ⟨r.thin,fun {_ _} rx yx => r.spine.axis rx yx⟩
  exact fun ⟨thin,dist⟩ => hs_name_back s thin dist

#print axioms hs_name_law
#print axioms hs_name_table
#print axioms hs_name_back
#print axioms hs_name_at
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
