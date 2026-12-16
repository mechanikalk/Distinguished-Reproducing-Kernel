import ReturnMidSurjBridge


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

/-- Motion represented by its full graph on incidence rows. The only
    extra clause allows a different name for the same image row. -/
def mi_surj_action (K L : X → X → X → Prop) (D : X → X → Prop) :=
  ro_sign_motion K L D ∧ ∀ {x y z}, D x y → SameRow (Links K) y z → D x z

theorem mi_surj_close (du : Partners K L e f o) (m : ro_sign_motion K L D) :
    mi_surj_action K L (SaturateRows (Links K) D) := by
  refine ⟨mi_surj_sat du m,?_⟩
  rintro x y z ⟨u,xu,uy⟩ yz
  exact ⟨u,xu,fun w => (uy w).trans (yz w)⟩

theorem mi_surj_identity (du : Partners K L e f o) :
    mi_surj_action K L (SameRow (Links K)) := by
  refine ⟨⟨fun x => ⟨x,fun _ => Iff.rfl⟩,?_⟩,fun a b w => (a w).trans (b w)⟩
  exact fun a b => (nx_echo_iff du).mpr (.inl (total_probe_rows links_swap a b))

theorem mi_surj_action_onto (du : Partners K L e f o) (d : mi_surj_action K L D)
    (z : X) : ∃ x, D x z := by
  obtain ⟨x,_,xy,yz⟩ := mi_surj_onto du d.1 z
  exact ⟨x,d.2 xy yz⟩

theorem mi_surj_action_pre (du : Partners K L e f o) (d : mi_surj_action K L D)
    (xy : D x y) (xz : SameRow (Links K) x z) : D z y := by
  obtain ⟨w,zw⟩ := d.1.1 z
  have yw := (mi_surj_rows du d.1 xy zw).mp xz
  exact d.2 zw (fun u => (yw u).symm)

theorem mi_surj_action_reverse (du : Partners K L e f o) (d : mi_surj_action K L D) :
    mi_surj_action K L (Reverse D) :=
  ⟨mi_surj_inverse du d.1 (mi_surj_action_onto du d),
   fun h k => mi_surj_action_pre (D:=D) du d h k⟩

theorem mi_surj_action_chain (du : Partners K L e f o)
    (m : mi_surj_action K L M) (n : mi_surj_action K L N) :
    mi_surj_action K L (Chain M N) := by
  refine ⟨mi_surj_chain du m.1 n.1,?_⟩
  rintro x y z ⟨a,xa,ay⟩ yz
  exact ⟨a,xa,n.2 ay yz⟩

theorem mi_surj_action_cancel (du : Partners K L e f o) (d : mi_surj_action K L D) :
    Chain D (Reverse D) x y ↔ SameRow (Links K) x y := by
  constructor
  · rintro ⟨w,xw,yw⟩
    exact (mi_surj_rows du d.1 xw yw).mpr (fun _ => Iff.rfl)
  intro h
  obtain ⟨z,xz⟩ := d.1.1 x
  exact ⟨z,xz,mi_surj_action_pre (D:=D) du d xz h⟩

/-- Both inverse laws and both unit laws hold by pointwise equivalence.
    The unit is row equality even where point names need not be unique. -/
theorem mi_surj_laws (du : Partners K L e f o) (d : mi_surj_action K L D) :
    let R := SameRow (Links K)
    (Chain D (Reverse D) x y ↔ R x y) ∧ (Chain (Reverse D) D x y ↔ R x y) ∧
    (Chain R D x y ↔ D x y) ∧ (Chain D R x y ↔ D x y) := by
  intro R
  refine ⟨mi_surj_action_cancel du d,
    mi_surj_action_cancel du (mi_surj_action_reverse du d),?_,?_⟩
  · refine ⟨?_,fun h => ⟨x,fun _ => Iff.rfl,h⟩⟩
    rintro ⟨z,xz,zy⟩
    exact mi_surj_action_pre (D:=D) du d zy (fun u => (xz u).symm)
  exact ⟨fun ⟨_,xz,zy⟩ => d.2 xz zy,fun h => ⟨y,h,fun _ => Iff.rfl⟩⟩

#print axioms mi_surj_action
#print axioms mi_surj_close
#print axioms mi_surj_identity
#print axioms mi_surj_action_onto
#print axioms mi_surj_action_pre
#print axioms mi_surj_action_reverse
#print axioms mi_surj_action_chain
#print axioms mi_surj_action_cancel
#print axioms mi_surj_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
