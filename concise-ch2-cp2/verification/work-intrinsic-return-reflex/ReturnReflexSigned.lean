import ReturnReflexReverse
import ReturnReflexGauge
import ReturnReflexContact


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

/-- Candidate tables, defined only by the incidence rules and
    reproducing a joint observation in one position. -/
def rf_observe (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop) :=
  ∃ A, rf_exact Q A ∧ Agree K (rf_value Q A e) ∧ Agree L (rf_partner Q A e)

theorem rf_conditions (h : ev_input Q e o) : rf_exact Q A ↔ rf_rule Q A := by
  obtain ⟨_,st⟩ := ev_forward h
  exact rf_exact_iff st.1.spine st.from_contact (ev_commute st.1.spine h.2.2.2)

theorem rf_edges (h : ev_input Q e o) (r : rf_exact Q A) :
    Q x y ↔ rf_silent_image Q (A x y) := by
  obtain ⟨_,st⟩ := ev_forward h
  exact rf_contact st.1.spine st.from_contact (ev_commute st.1.spine h.2.2.2)
    ((rf_conditions h).mp r)

theorem rf_exists (h : ev_input Q e o) : ∃ A, rf_exact Q A := by
  obtain ⟨_,st⟩ := ev_forward h
  exact ⟨_,(rf_conditions h).mpr (rf_example st.1.spine st.from_contact)⟩

theorem rf_agrees (h : ev_input Q e o) (r : rf_exact Q A) :
    Agree (rf_value Q A e) (ev_kernel Q e) ∧ Agree (rf_partner Q A e) (ev_partner Q e) := by
  obtain ⟨f,st⟩ := ev_forward h
  have p := st.1.spine
  have ab : Abelian Q e f := ev_commute p h.2.2.2
  have r := (rf_conditions h).mp r
  exact ⟨rf_kernel p st.from_contact ab r,rf_dual p st.from_contact ab r⟩

theorem rf_seen (h : ev_input Q e o) :
    rf_observe Q e K L ↔ Agree K (Dual Q e true) ∧ Agree L (Dual Q e false) := by
  have read {A} (r : rf_exact Q A) :
      Agree (rf_value Q A e) (Dual Q e true) ∧ Agree (rf_partner Q A e) (Dual Q e false) := by
    obtain ⟨a,b⟩ := rf_agrees h r
    exact ⟨fun x y z => (a _ _ _).trans (ev_formula h x y z),
      fun x y z => (b _ _ _).trans (ev_other h x y z)⟩
  constructor
  · rintro ⟨_,r,k,l⟩
    obtain ⟨a,b⟩ := read r
    exact ⟨fun x y z => (k x y z).trans (a _ _ _),fun x y z => (l x y z).trans (b _ _ _)⟩
  rintro ⟨k,l⟩
  obtain ⟨A,r⟩ := rf_exists h
  obtain ⟨a,b⟩ := read r
  exact ⟨A,r,fun x y z => (k x y z).trans (a _ _ _).symm,
    fun x y z => (l x y z).trans (b _ _ _).symm⟩

/-- The hypotheses contain no candidate update and neither table.
    The response family exists and all its possible names agree. -/
theorem rf_signed (h : rf_law Q e o) :
    (∃ A, rf_exact Q A) ∧
    (∀ A B, rf_exact Q A → rf_exact Q B → ∀ x y w u v, A x y w u → B x y w v → SameRow Q u v) ∧
    ev_shared Q ∧ (∃ K L, rf_observe Q e K L) ∧
    ∀ K L, rf_observe Q e K L ↔ Agree K (Dual Q e true) ∧ Agree L (Dual Q e false) := by
  obtain ⟨g,all⟩ := rf_forward h
  obtain ⟨_,st⟩ := ev_forward g
  obtain ⟨A,r⟩ := rf_exists g
  exact ⟨⟨A,r⟩,fun _ _ a b _ _ _ _ _ u v => rf_unique st.1.spine st.from_contact
      ((rf_conditions g).mp a) ((rf_conditions g).mp b) u v,
    all,⟨rf_value Q A e,rf_partner Q A e,A,r,fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩,
    fun _ _ => rf_seen g⟩

theorem rf_labels (h : ev_input Q e o) (r : rf_observe Q e K L) (x y : X) :
    AxisValue Q e (K x y) ∧ AxisValue Q e (L x y) := by
  obtain ⟨a,b⟩ := (rf_seen h).mp r
  obtain ⟨_,st⟩ := ev_forward h
  have p := st.1.spine
  have read (sign : Bool) {T : X → X → X → Prop} (u : Agree T (Dual Q e sign)) :
      AxisValue Q e (T x y) := by
    obtain ⟨z,rz,v,uniq⟩ := dual_value p st.from_contact (ev_commute p h.2.2.2) sign x y
    exact ⟨z,rz,(u x y z).mpr v,fun w t => uniq w ((u _ _ _).mp t)⟩
  exact ⟨read true a,read false b⟩

#print axioms rf_observe
#print axioms rf_conditions
#print axioms rf_edges
#print axioms rf_exists
#print axioms rf_agrees
#print axioms rf_seen
#print axioms rf_signed
#print axioms rf_labels
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
