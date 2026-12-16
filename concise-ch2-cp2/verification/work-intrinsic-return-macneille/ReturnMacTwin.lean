import ReturnMacProbe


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


variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

/-- Agree on all generated lower probes across the two planes. -/
def mc_twin (T : X → Y → Prop) (U : X → Prop) (V : Y → Prop) :=
  ∀ a b, T a b → (U a ↔ V b)

theorem mc_flip (w : mc_twin T U V) : mc_twin (fun y x => T x y) V U :=
  fun _ _ i => (w _ _ i).symm

theorem mc_reflect (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f)
    (m : ge_match Q e f o R E F O T) {A : X → Prop} {B : Y → Prop}
    (u : mc_state Q e f U) (a : mc_state Q e f A)
    (w : mc_twin T U V) (z : mc_twin T A B) (sub : ∀ b, V b → B b) :
    ∀ x, U x → A x := by
  apply mc_compare h s bd u a
  intro x cx ux
  obtain ⟨b,xb⟩ := m.2.1 x cx
  exact (z _ _ xb).mpr (sub b ((w _ _ xb).mp ux))

theorem mc_preserves (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f)
    (k : rf_law R E O) (t : Start R E F O) (bd' : hr_bounded R E F)
    (m : ge_match Q e f o R E F O T) {A : X → Prop} {B : Y → Prop}
    (u : mc_state Q e f U) (v : mc_state R E F V)
    (a : mc_state Q e f A) (b : mc_state R E F B)
    (w : mc_twin T U V) (z : mc_twin T A B) :
    (∀ x, U x → A x) ↔ (∀ y, V y → B y) :=
  ⟨mc_reflect k t bd' (cx_reverse m) v b (mc_flip w) (mc_flip z),
    mc_reflect h s bd m u a w z⟩

theorem mc_twin_point (h : rf_law Q e o) (s : Start Q e f o) (t : Start R E F O)
    (m : ge_match Q e f o R E F O T) (i : T x I) :
    mc_twin T (mc_point Q e f x) (mc_point R E F I) :=
  fun _ _ j => ge_match_order_iff h s t m j i

/-- Transport a state by taking the hull of its generated readings. -/
theorem mc_send (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f)
    (k : rf_law R E O) (t : Start R E F O) (bd' : hr_bounded R E F)
    (m : ge_match Q e f o R E F O T) (u : mc_state Q e f U) :
    ∃ V, mc_state R E F V ∧ mc_twin T U V ∧
      ∀ W, mc_state R E F W → mc_twin T U W → ∀ y, W y ↔ V y := by
  let B := fun y => ∃ x, U x ∧ T x y
  have fixed : ∀ y, B y → Adjoint R E F y y := by
    rintro _ ⟨_,_,j⟩
    exact cb_real t (m.1 j).2
  have up {x y} (j : T x y) (a : lub_upper Q e f U x) : lub_upper R E F B y := by
    refine ⟨cb_real t (m.1 j).2,?_⟩
    rintro b ⟨a',ua,i⟩
    exact ge_match_order h s t m i j (a.2 a' ua)
  obtain ⟨a,ca,ua⟩ := mc_lower h s bd u
  obtain ⟨I,ai⟩ := m.2.1 a ca
  obtain ⟨b,cb,ub⟩ := mc_above s bd u
  obtain ⟨J,bj⟩ := m.2.1 b cb
  have v := mc_close t fixed ⟨I,a,ua,ai⟩ ⟨J,up bj ub⟩
  have twin : mc_twin T U (mc_hull R E F B) := by
    intro x y i
    refine ⟨fun ux => mc_in (cb_real t (m.1 i).2) ⟨x,ux,i⟩,?_⟩
    intro vy
    apply (mc_upper_probes h s bd u (cb_real s (m.1 i).1)).mpr
    intro z cz high
    obtain ⟨w,j⟩ := m.2.1 z cz
    exact (ge_match_order_iff h s t m i j).mpr (vy.2 w (up j high))
  refine ⟨_,v,twin,?_⟩
  intro W w matchW y
  exact ⟨(mc_preserves h s bd k t bd' m u w u v matchW twin).mp (fun _ a => a) y,
    (mc_preserves h s bd k t bd' m u v u w twin matchW).mp (fun _ a => a) y⟩

#print axioms mc_twin
#print axioms mc_flip
#print axioms mc_reflect
#print axioms mc_preserves
#print axioms mc_twin_point
#print axioms mc_send
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
