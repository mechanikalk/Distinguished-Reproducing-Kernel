import ReturnCalBranch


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

/-- Matching the unit in every evaluation and having the ordered
    products still permit the unit endpoint to have no witness. -/
theorem ca_none :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o : X) (r : ReturnsAt K e f o),
      Partners K L e f o ∧ WholeComparison K ∧ (∀ u, dg_uniform K u ↔ u=e) ∧
      (∀ A, dg_run K A → Agree K A ∧ ∃ B, FullReply A B ∧ dg_run K B ∧ Expands A B) ∧
      (∃ d, ordered_products r.spine d) ∧ (¬ ∃ y t, ca_leg K o e y t) ∧ ¬ ca_sentence K := by
  obtain ⟨X,K,L,e,f,o,r,du,w,_,_,_,prod,miss,_,_,bad,_⟩ := ptl_gap
  refine ⟨X,K,L,e,f,o,r,du,w,dg_uniform_iff r,?_,prod,?_,fun h => bad ((ca_datum r).mpr h)⟩
  · intro A run
    obtain ⟨eq,_,next⟩ := dg_every r run
    exact ⟨eq,next⟩
  intro h
  obtain ⟨u,hu⟩ := (ca_point r e).mp h
  exact miss u hu

/-- A fixed-involution model meets even the one-point avoidance rule
    everywhere live. At the unit it has exactly two observable choices. -/
theorem ca_real :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X) (r : ReturnsAt K e f o),
      Partners K (Dual (Links K) e false) e f o ∧ (∀ u, dg_uniform K u ↔ u=e) ∧
      (∀ x, x≠o → ∀ z, ∃ y t, ca_leg K o x y t ∧ y≠z) ∧
      (∃ x y t, ca_leg K o e x t ∧ ca_leg K o e y t ∧ ¬ SameRow (Links K) x y ∧
        ∀ z u, ca_leg K o e z u → u=t ∧ (SameRow (Links K) z x ∨ SameRow (Links K) z y)) ∧
      ¬ ct_pair r.spine ∧ ¬ ca_sentence K := by
  obtain ⟨X,K,e,f,o,r,_,_,_,_,heat,_,_,_,_,bad⟩ := ex_real
  have no := fun h => bad ((ca_datum r).mpr h)
  have all := fun x => (ca_point r x).mpr (heat x)
  exact ⟨X,K,e,f,o,r,nx_partner r,dg_uniform_iff r,fun x nx => ca_two r nx (heat x),
    ca_exact_two r all no,fun h => no ((ca_branch r all).1.mpr h),no⟩

/-- A closed example with both operators and extension at every endpoint. -/
theorem ca_example :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o : X) (r : ReturnsAt K e f o),
      Partners K L e f o ∧ (∀ u, dg_uniform K u ↔ u=e) ∧ ca_sentence K ∧
      ct_pair r.spine ∧ ∀ x, x≠o → ∀ S : X → Prop, Batch S →
        ∃ y t, ca_leg K o x y t ∧ ∀ z, S z → ¬ SameRow (Links K) y z := by
  obtain ⟨X,K,L,e,f,o,r,du,_,un,_,d⟩ := dg_example
  have h := (ca_datum r).mp d
  have heat := ((positive_cycle_iff r).mp ((script_sign_history_iff r).mp
    ((cl_iff r).mp (ca_force r h)))).2
  exact ⟨X,K,L,e,f,o,r,du,un,h,((ca_branch r (fun x => (ca_point r x).mpr (heat x))).1.mp h),
    (ca_extend r).mp h⟩

#print axioms ca_none
#print axioms ca_real
#print axioms ca_example
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
