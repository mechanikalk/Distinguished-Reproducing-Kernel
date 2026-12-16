import ReturnMidSurjFrame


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
variable {x' y' z' w' u' v' : X}

theorem mi_surj_edge (du : Partners K L e f o) (m : ro_sign_motion K L D)
    (dx : D x u) (dy : D y v) : Links K x y ↔ Links K u v := by
  rcases ro_sign_cell du m dx dy with h|h
  · exact pr_edge h
  exact (pr_edge h).trans ⟨links_swap,links_swap⟩

theorem mi_surj_sat (du : Partners K L e f o) (m : ro_sign_motion K L D) :
    ro_sign_motion K L (SaturateRows (Links K) D) := by
  constructor
  · intro x
    obtain ⟨u,dx⟩ := m.1 x
    exact ⟨u,u,dx,fun _ => Iff.rfl⟩
  rintro x y u v ⟨a,dx,ru⟩ ⟨b,dy,rv⟩
  apply (nx_echo_iff du).mpr
  rcases ro_sign_cell du m dx dy with h|h
  · exact .inl fun T t => (h T t).trans (total_probe_rows links_swap ru rv T t)
  exact .inr fun T t => (h T t).trans (total_probe_rows links_swap rv ru T t)

/-- Adding every name of an attained row gives a two-sided bridge.
    The original motion is only assumed total on its source. -/
theorem mi_surj_bridge (du : Partners K L e f o) (m : ro_sign_motion K L D) :
    Bridge (Links K) (Links K) (SaturateRows (Links K) D) := by
  have ms := mi_surj_sat du m
  exact ⟨ms.1,mi_surj_onto du m,mi_surj_edge du ms⟩

theorem mi_surj_rows (du : Partners K L e f o) (m : ro_sign_motion K L D)
    (dx : D x u) (dy : D y v) : SameRow (Links K) x y ↔ SameRow (Links K) u v := by
  constructor
  · intro h z
    obtain ⟨w,b,dw,hb⟩ := mi_surj_onto du m z
    have change {a} : Links K a b ↔ Links K a z :=
      ⟨fun l => links_swap ((hb a).mp (links_swap l)),
       fun l => links_swap ((hb a).mpr (links_swap l))⟩
    exact change.symm.trans ((mi_surj_edge du m dx dw).symm.trans
      ((h w).trans ((mi_surj_edge du m dy dw).trans change)))
  intro h w
  obtain ⟨z,dw⟩ := m.1 w
  exact (mi_surj_edge du m dx dw).trans ((h z).trans (mi_surj_edge du m dy dw).symm)

theorem mi_surj_inverse (du : Partners K L e f o) (m : ro_sign_motion K L D)
    (onto : ∀ z, ∃ x, D x z) : ro_sign_motion K L (Reverse D) := by
  refine ⟨onto,?_⟩
  intro x y u v dx dy
  apply (nx_echo_iff du).mpr
  rcases ro_sign_cell du m dx dy with h|h
  · exact .inl fun T t => (h T t).symm
  exact .inr fun T t => (ro_sign_flip (datum_returns_at du.1).spine h T t).symm

theorem mi_surj_chain (du : Partners K L e f o) (m : ro_sign_motion K L M)
    (n : ro_sign_motion K L N) : ro_sign_motion K L (Chain M N) := by
  constructor
  · intro x
    obtain ⟨a,xa⟩ := m.1 x
    obtain ⟨u,au⟩ := n.1 a
    exact ⟨u,a,xa,au⟩
  rintro x y u v ⟨a,xa,au⟩ ⟨b,yb,bv⟩
  apply (nx_echo_iff du).mpr
  rcases ro_sign_cell du m xa yb with h|h
  · exact (ro_sign_cell du n au bv).imp
      (fun k T t => (h T t).trans (k T t)) (fun k T t => (h T t).trans (k T t))
  exact (ro_sign_cell du n bv au).symm.imp
    (fun k T t => (h T t).trans (k T t)) (fun k T t => (h T t).trans (k T t))

#print axioms mi_surj_edge
#print axioms mi_surj_sat
#print axioms mi_surj_bridge
#print axioms mi_surj_rows
#print axioms mi_surj_inverse
#print axioms mi_surj_chain
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
