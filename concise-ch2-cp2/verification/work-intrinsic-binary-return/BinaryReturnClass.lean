import BinaryReturnOperators
import BinaryReturnExamples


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

/-- Every solution above Q is recovered by the binary construction,
    and changing the transverse mark alone makes no difference. -/
theorem br_fibre (s : Equivalent Q (Links K)) (d : cl_datum K) :
    ∃ e f o, br_law Q e f o ∧ rl_round Q e o ∧
      Agree K (br_table Q e f o) ∧ RealizesTable Q e f o K := by
  obtain ⟨e,f,o,v⟩ := cl_unmarked.mp d
  obtain ⟨r,hist⟩ := pp_exact.mp v
  have eq : Agree K (br_table Q e f o) := fun x y z =>
    (br_read_of r x y z).trans (bn_move_table s.reverse e f o x y z)
  exact ⟨e,f,o,br_law_of r s,(bn_move_round s _ _).mpr ((rl_history r).mpr hist),
    eq,r.datum,fun x y => (s x y).trans (r.expand.edges x y)⟩

/-- Any two returned solutions on the same binary graph are
    related by a probe symmetry carrying all the readings. -/
theorem br_class {B : X → X → X → Prop}
    (s : Equivalent Q (Links K)) (d : cl_datum K)
    (t : Equivalent Q (Links B)) (g : cl_datum B) :
    ∃ e a o, Origin Q o ∧ K o o e ∧ B o o a ∧ (Agree K B ↔ e=a) ∧
      (∃ D, ProbeSymmetry Q D ∧ CoherentMove D Q Q e a K B) ∧
      ∀ D, ProbeSymmetry Q D → (Corresponds D K B ↔ D e a) := by
  obtain ⟨e,f,o,h,rep,_,r⟩ := br_fibre s d
  obtain ⟨a,b,c,k,two,_,u⟩ := br_fibre t g
  have eq := r.spine.pin u.spine.origin
  subst c
  obtain ⟨_,_,D,m,ea⟩ := (br_unit_orbit h rep a o).mp ⟨b,k,two⟩
  have sd := (br_symmetry h (br_once_of h rep) D).mp m
  have cor := (state_iff r u).mpr ⟨probe_bridge sd,ea⟩
  exact ⟨e,a,o,r.spine.origin,(datum_returns_at r.1).1.1 o,(datum_returns_at u.1).1.1 o,
    r.unit u,⟨D,sd,(coherent_iff r u).mpr cor⟩,fun _ w =>
    ⟨fun v => ((state_iff r u).mp v).2,fun l => (state_iff r u).mpr ⟨probe_bridge w,l⟩⟩⟩

/-- Input symmetry need not preserve the output as a third
    movable point. The distinction persists for every solution. -/
theorem br_not_fixed (s : Equivalent Q (Links K)) (d : cl_datum K) :
    ∃ D, ProbeSymmetry Q D ∧ Transport K D ∧ ¬ Corresponds D K K := by
  obtain ⟨e,f,o,h,rep,eq,r⟩ := br_fibre s d
  obtain ⟨a,_,_,_,_,ne,_,_,atO,_,_,_,D,m,ea,_⟩ := br_opposite h rep
  have t : Transport K D := by
    refine ⟨m.1,m.2.1,?_⟩
    intro x y u v xu yv z
    exact (eq x y z).trans ((m.2.2 xu yv z).trans (eq u v z).symm)
  refine ⟨D,(br_symmetry h (br_once_of h rep) D).mp m,t,?_⟩
  intro cor
  obtain ⟨w,ow⟩ := t.1 o
  have oe := (eq o o e).mpr (atO o).1
  have wa := (cor.2 ow ow ea).mp oe
  have oa := (t.2.2 ow ow a).mpr wa
  have ae := datum_functional r.1 _ _ _ _ oa oe
  exact ne ae

#print axioms br_fibre
#print axioms br_class
#print axioms br_not_fixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
