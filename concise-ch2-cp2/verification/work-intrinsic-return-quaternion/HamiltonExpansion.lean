import HamiltonObstruction
import HamiltonFresh

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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

/-- The complete pre-cycle hypotheses, including an available phase,
are compatible with perpetual growth at every starting point. All old
entries remain in the history, and a new radial reading singles out
each positive time from the origin. Even so, no marks give a solution. -/
theorem hqm_expansion :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (M : X → X → Prop),
      cpx_base Q e o M ∧ rg_recur Q M ∧ er_fresh Q e M ∧
      (∀ x y, M x y → ¬ SameRow Q x y) ∧
      (∀ x n, let S := gr_past Q M x n
        let T := gr_past Q M x (n+1)
        (∀ u, S u → T u) ∧
        (∀ K : X → X → X → Prop, ∀ u v w, S u → S v → S w →
          (Growth.Seen K T u v w ↔ Growth.Seen K S u v w)) ∧
        ∃ y, gr_path M x (n+1) y ∧ T y ∧ ¬ S y ∧
          ∀ z, (T z ∧ ¬ S z) ↔ SameRow Q y z) ∧
      (∀ n, ∃ y t, gr_path M o (n+1) y ∧ Radial Q e t ∧ Q y t ∧
        (∀ z, gr_past Q M o n z → ¬ Q z t) ∧
        ∀ j z, gr_path M o j z → (Q z t ↔ j=n+1)) ∧
      (∃ P J i j t, pmv_pair Q P J ∧ P e i ∧ J j e ∧ Q i t ∧ ¬ Q j t) ∧
      ¬ cpx_datum Q ∧ ∀ a K L, ¬ rf_solution Q a K L := by
  have u := hqm_unital
  have b := Concise.TransverseLab.contact_base (F:=Hamilton.H FieldModel.Euclid.Line)
  have recurs := Concise.TransverseLab.no_fixed (F:=Hamilton.H FieldModel.Euclid.Line)
  have live := (rdr_alternatives (cpx_read b)).resolve_left
    (fun ⟨x,_,xx⟩ => hqm_motion x xx)
  exact ⟨_,_,_,_,_,b,recurs,live.1,live.2,hqm_grows u,hqm_fresh u,
    cpx_witness b recurs,(Concise.TransverseLab.obstruction Hamilton.order_matters).2.2,
    hqm_no_solution⟩

#print axioms hqm_expansion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
