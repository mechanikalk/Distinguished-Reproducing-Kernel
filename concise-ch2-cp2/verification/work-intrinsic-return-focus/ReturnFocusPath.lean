import ReturnResidualSolution
import ReturnResidualModels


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

/-- One meeting followed by one common step. -/
def fc_path (Q : X → X → Prop) (e a b : X) (D : X → X → Prop) :=
  ∃ U V z, sc_pair Q U V ∧ sc_pair Q D D ∧ U e z ∧ V b z ∧ D b a

/-- Only the targets are quantified universally. The witnesses
    for a may depend on h and conversely. The final two steps are
    compared only when both start at the reference. -/
def fc_targets (Q : X → X → Prop) (e o : X) :=
  ∀ a h, Radial Q e a → Radial Q e h → a=o ∨ h=o ∨
    ∃ b k D C, fc_path Q e a b D ∧ fc_path Q e h k C ∧
      (b=e → k=e → rs_edge Q D D C)

theorem fc_once (h : fc_targets Q e o) (ra : Radial Q e a) :
    a=o ∨ ∃ b D, fc_path Q e a b D := by
  rcases h a a ra ra with eq|eq|⟨b,_,D,_,p,_⟩
  · exact .inl eq
  · exact .inl eq
  exact .inr ⟨b,D,p⟩

theorem fc_once_of (g : ir_base Q e o) (c : sc_cycle Q e o) (ra : Radial Q e a) :
    a=o ∨ ∃ b D, fc_path Q e a b D := by
  have ne := sc_live g.1 g.2.2.1
  rcases rb_shift_partner ne (rb_local_of g c) ra with eq|⟨M,N,m,ea⟩
  · exact .inl eq
  obtain ⟨U,V,D,z,b,u,d,ez,bz,ba⟩ := ex_axis g.2.1 ne (ex_replay g c) m ea
  exact .inr ⟨b,_,U,V,z,u,sc_join d d,ez,bz,ba⟩

theorem fc_targets_of (g : ir_base Q e o) (c : sc_cycle Q e o) : fc_targets Q e o := by
  intro a h ra rh
  rcases fc_once_of g c ra with eq|⟨b,D,U,V,z,u,d,ez,bz,ba⟩
  · exact .inl eq
  rcases fc_once_of g c rh with eq|⟨k,C,P,T,t,p,q,et,kt,kh⟩
  · exact .inr (.inl eq)
  exact .inr (.inr ⟨b,k,D,C,⟨U,V,z,u,d,ez,bz,ba⟩,⟨P,T,t,p,q,et,kt,kh⟩,
    fun _ _ => rs_weaken (rs_cross g c q) d⟩)

theorem fc_sample (p : Spine Q e f o) (h : fc_targets Q e o) :
    ex_sample Q (fun D => sc_pair Q D D) := by
  intro M N m
  obtain ⟨a,ea⟩ := m.1.1 e
  have ra := (p.aligned_axis a).mp (m.1.aligned ea)
  obtain ⟨b,D,U,V,z,u,d,ez,bz,ba⟩ := (fc_once h ra).resolve_left
    (fun eq => p.unit ((sc_origin m ea).mpr (eq.symm ▸ p.origin)))
  exact ⟨e,a,U,V,D,z,b,p.unit,ea,u,d,ez,bz,ba⟩

#print axioms fc_path
#print axioms fc_targets
#print axioms fc_once
#print axioms fc_once_of
#print axioms fc_targets_of
#print axioms fc_sample
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
