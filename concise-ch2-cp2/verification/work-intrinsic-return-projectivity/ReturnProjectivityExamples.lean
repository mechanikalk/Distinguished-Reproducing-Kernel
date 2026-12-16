import ReturnProjectivityDegree
import ReturnDirectionExamples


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


variable {L : X → X → X → Prop}
variable {s n g : X}

/-- Test the lower bound on either incidence. The upper bound is
    automatic on an already returning compact table. -/
theorem pj_readback (r : ReturnsAt K e f o) :
    pj_base (Links K) e o ∧ pj_bound (Links K) ∧
    (pj_law (Links K) e o ↔ cl_full K) ∧
    (pj_one (Links (sh_table K)) ↔ cl_full K) := by
  have d : dg_base (Links K) e o := dg_representation.mpr
    ⟨r.spine.origin,K,fun _ _ => Iff.rfl,datum_full r.datum,(dg_uniform_iff r e).mpr rfl⟩
  obtain ⟨g,b⟩ := pj_start.mpr (dg_start.mp d)
  have h := (pj_kernel_one r).trans (dr_iff r)
  exact ⟨g,b,⟨fun t => h.mp t.2.2,fun t => ⟨g,b,h.mpr t⟩⟩,
    (pj_polar_tests (sh_partner r)).2.symm.trans h⟩

/-- Starting with no model argument, obtain one successful input,
    both tables and a single exhausting history. -/
theorem pj_closed :
    ∃ (X : Type) (K L : X → X → X → Prop) (e o : X) (A : Nat → X → Prop),
      pj_law (Links K) e o ∧ pj_datum (Links K) ∧ pj_datum (Links L) ∧
      po_observe (Links K) e K L ∧ po_observe (Links L) e K L ∧
      Agree K (Dual (Links K) e true) ∧ Agree L (Dual (Links K) e false) ∧
      (∀ S : X → Prop, Batch S → ∃ m, ∀ n, m ≤ n → ∀ x, S x → A n x) ∧
      (∀ n, Batch (A n) ∧ cl_larger K (A n) (A (n+1))) := by
  obtain ⟨X,K,e,_,o,A,r,h,sp,_,_,cover,steps⟩ := dr_closed
  have law := (pj_readback r).2.2.1.mpr ((dr_iff r).mp sp)
  obtain ⟨_,i,L,run⟩ := dr_selection.mp h
  have t := fj_run_iff.mp (it_run_iff.mp run)
  obtain ⟨_,a,b,k,l,unit,_⟩ := pj_again t
  have eq : i=e := ((dg_read r).1 o i).mp ((unit o i).mpr rfl)
  subst i
  exact ⟨X,K,L,e,o,A,law,a,b,k,l,(pj_selection a).mp k |>.2.2.1,
    (pj_selection a).mp k |>.2.2.2,cover,steps⟩

/-- An invariant direction cannot be inferred from the upper bound,
    a uniform unit and even the 3/2 responses at every point. -/
theorem pj_real_closed :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X) (M : X → X → Prop),
      pj_base (Links K) e o ∧ pj_bound (Links K) ∧ Expands K K ∧
      (∀ u, dg_uniform K u ↔ u=e) ∧ (∀ x, ∃ w, Temperature.Response K e f x 3 2 w) ∧
      pj_pair (Links K) M M ∧ ¬ dr_invariant (Links K) M ∧ ¬ pj_one (Links K) := by
  obtain ⟨X,K,e,f,o,_,M,r,ex,un,heat,_,_,pair,_,_,bad,_⟩ := dr_real_closed
  obtain ⟨g,b,_⟩ := pj_readback r
  have s := (pj_kernel_pair r).mpr pair
  exact ⟨X,K,e,f,o,M,g,b,ex,un,heat,s,bad,fun t => bad (t M M s)⟩

/-- A different chart passes the product test but misses a thermal
    response. The lower bound fails in both polarities. -/
theorem pj_gap_closed :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o : X) (r : ReturnsAt K e f o),
      pj_base (Links K) e o ∧ pj_bound (Links K) ∧ Partners K L e f o ∧
      Expands K K ∧ (∀ u, dg_uniform K u ↔ u=e) ∧ (∃ D, ordered_products r.spine D) ∧
      (∀ i j, Temperature.Decays K e f i j ↔ j < i) ∧
      (∀ w, ¬ Temperature.Response K e f e 3 2 w) ∧
      ¬ pj_one (Links K) ∧ ¬ pj_one (Links L) := by
  obtain ⟨X,K,L,e,f,o,r,du,ex,un,prod,dec,miss,_,bad,_⟩ := dr_gap_closed
  obtain ⟨g,b,_⟩ := pj_readback r
  have no := fun t => bad ((dr_polar_test du).mp ((pj_kernel_one r).mp t))
  exact ⟨X,K,L,e,f,o,r,g,b,du,ex,un,prod,dec,miss,no,fun t => no ((pj_polar_tests du).2.mpr t)⟩

#print axioms pj_readback
#print axioms pj_closed
#print axioms pj_real_closed
#print axioms pj_gap_closed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
