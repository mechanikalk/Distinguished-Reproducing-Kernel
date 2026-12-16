import SymmetryCoreRecord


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

/-- A common recurrence of any positive length suffices for the
    orbit of length two and all the indicated measurements.
    The input does not name the second direction or a phase. -/
theorem sc_outcome (g : sc_base Q e o) (c : sc_cycle Q e o) :
    let A := Dual Q e true
    ∃ f, Start Q e f o ∧ Equivalent Q (Links A) ∧ cl_datum A ∧
      sc_read Q e o (fun M => Chain M M) ∧
      (∀ x y, ¬ Origin Q x → (sx_quiet Q x y ↔ Projective.pairing Q e x y o)) ∧
      (∀ x y, ¬ Origin Q x → (sx_next Q (sx_quiet Q x) y ↔ Aligned Q x y)) ∧
      Agree (ReadQ A) (Projective.quadrance Q e true) ∧
      Agree (ReadS A) (Projective.spread Q e true) ∧
      (∀ n : Nat, fold_record A n (sc_datum Q)) ∧
      ∃ r : ReturnsAt A e f o,
        (∀ x, ∃ (n m : Nat) (w : X), 0 < m ∧ m+m < n+n+1 ∧
          Temperature.Response A e f x (n+n+1) (m+m) w) ∧
        ∃ i, ordered_phase r.spine i ∧ ordered_products r.spine (ordered_scale r.spine i) := by
  obtain ⟨f,st,rep⟩ := sc_recover.mp ⟨g,c⟩
  obtain ⟨r,h,q,d⟩ := sx_dual st
  have p := (start_iff.mp st).realizes.spine
  obtain ⟨i,ph,prod,_⟩ := sc_rotate st c
  exact ⟨f,st,h,sx_solution st rep,sc_square (sc_collapse g c).2,
    fun _ _ nx => sx_perp p nx,sn_cycle st,q,d,
    fun n => fold_write r n _ ⟨e,o,g,c⟩,r,((sc_joint st).mp c).2,i,ph,prod⟩

/-- No point, relation, chart or field premise. -/
theorem sc_exists :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X),
      let A := Dual Q e true
      sc_base Q e o ∧ sc_cycle Q e o ∧ Equivalent Q (Links A) ∧ cl_datum A ∧
      (∀ D, sc_turn Q D ↔ Transport A D) ∧ (∀ M N, sc_pair Q M N ↔ LinkedPair A M N) ∧
      (∀ n : Nat, fold_record A n (sc_datum Q)) ∧
      ∃ a, a≠e ∧ sc_base Q a o ∧ sc_cycle Q a o ∧ ¬ Agree A (Dual Q a true) := by
  obtain ⟨X,Q,e,f,o,_,_,_,rep,st,h,d,_⟩ := sx_exists
  have g := sc_base_of st
  have c := sc_cycle_of st rep
  obtain ⟨a,_,_,_,ne,t,two,_,diff,_⟩ := sx_opposite st rep
  exact ⟨X,Q,e,o,g,c,h,d,(sc_symmetries st).1,(sc_symmetries st).2,
    fun n => fold_write (sx_dual st).1 n _ ⟨e,o,g,c⟩,
    a,ne,sc_base_of t,sc_cycle_of t two,diff⟩

#print axioms sc_outcome
#print axioms sc_exists
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
