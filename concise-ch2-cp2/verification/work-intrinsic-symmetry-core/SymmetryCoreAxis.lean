import SymmetryCorePair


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

theorem sc_probe (s : Equivalent Q (Links K)) :
    ProbeHit Q M x y ↔ ProbeHit (Links K) M x y :=
  exists_congr fun _ => and_congr Iff.rfl (s _ _)

theorem sc_coupled (s : Equivalent Q (Links K)) (m : sc_turn Q D) : Coupled K D :=
  ⟨m.1,m.2.1,fun l r _ _ p => (sc_probe s).symm.trans
    ((m.2.2 l r _ _ (sc_pair_of s p)).trans (sc_probe s))⟩

theorem sc_turn_of (sym : ∀ x y, Q x y → Q y x) (s : Equivalent Q (Links (sx_edges Q e o)))
    (m : ProbeSymmetry Q D) : sc_turn Q D := by
  have h := bn_move_symmetry s m
  exact ⟨m.1,m.2.1,fun a b _ _ p => (sc_probe s).trans
    ((rl_probes (h.2.2 a b) (sc_link sym s p)).trans (sc_probe s).symm)⟩

theorem sc_parallel (p : Spine Q e f o) (m : sc_pair Q M N) :
    Generation.Parallel Q M := by
  have sym : ∀ x y, Q x y → Q y x := fun _ _ => p.symmetric
  have s := sx_graph sym p.origin p.unit
  exact parallel_under s.reverse (sc_link sym s m).parallel

theorem sc_fixed (p : Spine Q e f o) (m : sc_pair Q M N) : M o o := by
  obtain ⟨x,ox⟩ := m.1.1 o
  exact p.pin ((sc_origin m ox).mp p.origin) ▸ ox

theorem sc_target (rep : sc_repeat Q e o) (ra : Radial Q e a) :
    a=o ∨ (∃ M N z, sc_pair Q M N ∧ M e z ∧ M z a) ∧ ∀ b, SameRow Q a b → b=a := by
  rcases rep a ra with eq|⟨M,N,m,all⟩
  · exact .inl eq
  have atId := all _ _ (sc_refl Q)
  obtain ⟨z,ez⟩ := m.1.1 e
  obtain ⟨b,zb⟩ := m.1.1 z
  have eq : a=b := (atId b).mpr ⟨e,z,b,rfl,ez,zb,fun _ => Iff.rfl⟩
  subst b
  exact .inr ⟨⟨M,N,z,m,ez,zb⟩,fun w row => ((atId w).mpr ⟨e,z,a,rfl,ez,zb,row⟩).symm⟩

theorem sc_axis (sym : ∀ x y, Q x y → Q y x)
    (s : Equivalent Q (Links (sx_edges Q e o))) (zero : Origin Q o) (ne : ¬ Origin Q e)
    (rep : sc_repeat Q e o) : AxisOrbit (sx_edges Q e o) e o := by
  apply rl_axes_from _ ((s.origin o).mp zero) (fun z => ne ((s.origin e).mpr z))
  intro a ra
  rcases sc_target rep ((s.radial _ _).mpr ra) with eq|⟨⟨_,_,z,m,ez,za⟩,pin⟩
  · exact .inl eq
  have d := sc_link sym s m
  exact .inr ⟨⟨_,_,linked_join d d,z,ez,za⟩,fun b row =>
    pin b (fun t => (s _ _).trans ((row t).trans (s _ _).symm))⟩

#print axioms sc_probe
#print axioms sc_coupled
#print axioms sc_turn_of
#print axioms sc_parallel
#print axioms sc_fixed
#print axioms sc_target
#print axioms sc_axis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
