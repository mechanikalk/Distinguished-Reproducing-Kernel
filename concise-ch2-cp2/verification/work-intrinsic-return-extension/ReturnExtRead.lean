import ReturnExtBase
import ReturnExtParity
import ReturnExtMeet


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

variable {U V : X → X → Prop}
variable {S : X → Prop} {W : (X → X → Prop) → X → X → Prop}

/-- The two branches meet once. Only the motion acting equally on
    both arguments follows the iteration. Read the resulting point
    after any change of frame, retaining all prior incidences. -/
def ex_readout (Q : X → X → Prop) (e o : X)
    (W : (X → X → Prop) → X → X → Prop) :=
  ∀ a, Radial Q e a → a=o ∨ ∃ U V D, sc_pair Q U V ∧ sc_pair Q D D ∧
    ∀ M N, sc_pair Q M N → ∀ y, M a y ↔
      ∃ x z b v, M e x ∧ U x z ∧ V b z ∧ W D b v ∧ SameRow Q v y

theorem ex_chain (sym : ∀ x y, Q x y → Q y x) (u : sc_pair Q U V) (d : sc_pair Q D D) :
    sc_pair Q (Chain (Chain U (Reverse V)) D) (Chain (Chain V (Reverse U)) D) :=
  sc_join (sc_join u (ro_inverse (sc_swap sym u))) d

theorem ex_paths :
    (∃ t v, M e t ∧ Chain (Chain U (Reverse V)) D t v ∧ SameRow Q v y) ↔
    (∃ x z b v, M e x ∧ U x z ∧ V b z ∧ D b v ∧ SameRow Q v y) := by
  constructor
  · rintro ⟨x,v,ex,⟨b,⟨z,xz,bz⟩,bv⟩,row⟩
    exact ⟨x,z,b,v,ex,xz,bz,bv,row⟩
  rintro ⟨x,z,b,v,ex,xz,bz,bv,row⟩
  exact ⟨x,v,ex,⟨b,⟨z,xz,bz⟩,bv⟩,row⟩

/-- The same reading supplies the ordinary chart construction
    before we know how many steps the shared motion took. -/
theorem ex_initial (sym : ∀ x y, Q x y → Q y x) (run : sc_run Q e S W)
    (h : ex_readout Q e o W) : sc_read Q e o (fun M => M) := by
  intro a ra
  rcases h a ra with eq|⟨U,V,D,u,d,all⟩
  · exact .inl eq
  exact .inr ⟨_,_,ex_chain sym u (sc_pair_run run d),
    fun M N m y => (all M N m y).trans ex_paths.symm⟩

theorem ex_write (st : Start Q e f o)
    (rule : ∀ M N, sc_pair Q M N → ∀ a, M e a →
      ∃ U V D z b, sc_pair Q U V ∧ sc_pair Q D D ∧ U e z ∧ V b z ∧ W D b a)
    (run : sc_run Q e S W) : ex_readout Q e o W := by
  intro a ra
  rcases rl_one_hit (sx_of_start st).2 ra with eq|⟨⟨M,N,m,ea⟩,_⟩
  · exact .inl eq
  obtain ⟨U,V,D,z,b,u,d,ez,bz,ba⟩ := rule M N (sc_basic m) a ea
  have link := ex_chain (sx_env_of st).1 u (sc_pair_run run d)
  have p := ex_push st link (a:=a) ⟨b,⟨z,ez,bz⟩,ba⟩
  exact .inr ⟨U,V,D,u,d,fun R T t y => (p R T t y).trans ex_paths⟩

#print axioms ex_readout
#print axioms ex_chain
#print axioms ex_paths
#print axioms ex_initial
#print axioms ex_write
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
