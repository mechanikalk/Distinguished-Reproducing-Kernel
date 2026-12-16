import SignedOrbitTables
import SignedRawReport
import SignedFieldInterchange

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open EdgeTest Positive ScriptSign ReversalAxis

/-- On a start the comparison test is exactly the crossing condition
    at its own unit. Neither side assumes a response table. -/
theorem hs_orbit_start (st : Start Q e f o) :
    hs_interchange Q e ↔ hs_axis_closure Q e := by
  have p := st.1.spine
  have sym : ∀ x y, Q x y → Q y x := fun _ _ => p.symmetric
  have off := pure_axis_outside st
  exact ⟨hs_orbit_closure sym p.origin off,
    fun h => hs_orbit_of_roots (hs_order_roots sym p.origin (hs_start_order st) off p.unit h)⟩

theorem hs_orbit_point (r : ReturnsAt K e f o) :
    hs_interchange (Links K) e ↔ hs_point_return K :=
  (hs_orbit_start (dual_tests_start.mp (links_tests r.datum))).trans
    ((hs_path_axis r).symm.trans (hs_point_paths r).symm)

theorem hs_orbit_products (r : ReturnsAt K e f o) :
    hs_interchange (Links K) e ↔
      (∃ d, ordered_products r.spine d) ∧ ∀ x, ∃ w, Temperature.Response K e f x 3 2 w :=
  (hs_orbit_start (dual_tests_start.mp (links_tests r.datum))).trans (hs_heat_products r)

/-- No choice of compact orientation or unit is required as an
    input. The second table here is the literal dual on the same names. -/
theorem hs_orbit_face (pop : ∃ x y z, K x y z)
    (fixed : ∀ x y z, hs_rebuild K x y z ↔ K x y z) :
    (∀ x, ¬ Origin (Links K) x → hs_interchange (Links K) x) ∧
    ∀ H G, pmv_pair (Links K) H G →
      dr_pair K H G ∧ dr_pair (hs_dual K) H G ∧
        ∃ U V, sc_pair (Links K) U V ∧ dr_pair K U V ∧ dr_pair (hs_dual K) U V ∧
          (∀ {x y}, H x y → Chain U U x y) ∧ (∀ {x y}, G x y → Chain V V x y) := by
  obtain ⟨e,s|s⟩ := hs_face_runs.mp (hs_rebuild_fixed.mpr ⟨pop,fixed⟩)
  · have t : rax_solution (Links K) e K (hs_dual K) :=
      hs_replace_tables s (fun _ _ _ => Iff.rfl) (hs_group_duality s).1
    exact ⟨hs_orbit_all t,fun _ _ m => hs_orbit_twice t m⟩
  have t : rax_solution (Links K) e (hs_dual K) K :=
    hs_replace_tables s (hs_group_duality s).2 (fun _ _ _ => Iff.rfl)
  refine ⟨hs_orbit_all t,?_⟩
  intro H G m
  obtain ⟨g,h,U,V,p,v,u,first,second⟩ := hs_orbit_twice t m
  exact ⟨h,g,U,V,p,u,v,first,second⟩

/-- The new input recovers the full geometry recorded on both faces.
    Conversely one can read that record and recover the input. -/
theorem hs_orbit_record :
    ((∃ o f R N, hs_frame_base Q e o f R N) ∧ hs_interchange Q e) ↔
      ∃ o f K L, pure_record K (pure_record L (hs_geometry Q e o f K L)) := by
  constructor
  · intro input
    obtain ⟨K,L,s⟩ := hs_orbit_input.mp input
    obtain ⟨o,f,_,record,_⟩ := hs_recorded s
    exact ⟨o,f,K,L,record⟩
  rintro ⟨o,f,K,L,record⟩
  exact hs_orbit_input.mpr ⟨K,L,(pure_record_read (pure_record_read record)).2.1⟩

/-- Include the geometric input, the uniform comparison law and the
    tests on both faces in the proposition carried by the solution. -/
theorem hs_orbit_fold (s : rax_solution Q e K L) :
    ∃ o f, ∀ T, pure_chain K L
      (hs_geometry Q e o f K L ∧
        (∃ a b R N, hs_frame_base Q e a b R N) ∧ hs_interchange Q e ∧
        (∀ x, ¬ Origin Q x → hs_interchange Q x) ∧
        (∀ H G, pmv_pair Q H G ↔ LineMotion Q H ∧ LineMotion Q G ∧
          dr_pair K H G ∧ dr_pair L H G) ∧
        (hs_point_return K ∧ hs_path_return K) ∧ (hs_point_return L ∧ hs_path_return L)) T → T := by
  obtain ⟨o,f,g⟩ := hs_report s
  obtain ⟨base,test⟩ := hs_orbit_input.mpr ⟨K,L,s⟩
  refine ⟨o,f,rax_register _ ?_ X Q e K L s⟩
  exact ⟨g,base,test,hs_orbit_all s,fun _ _ => hs_orbit_exact s,hs_raw_tests s⟩

#print axioms hs_orbit_start
#print axioms hs_orbit_point
#print axioms hs_orbit_products
#print axioms hs_orbit_face
#print axioms hs_orbit_record
#print axioms hs_orbit_fold
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
