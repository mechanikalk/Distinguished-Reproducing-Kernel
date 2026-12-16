import ReturnProbeOrbit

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

/-- The omission matters even for a returned incidence. On every
growing calibrated incidence a different axial mark satisfies all the
other observations, including indefinite growth from zero. Its orbit
contains no positive comparison with that mark. -/
theorem pc_freeze (h : mt_process Q e o M) :
    (∀ H J, sc_pair Q H H → sc_pair Q J J → co_overlap Q H J) ∧
    ∃ a N, Radial Q e a ∧ a≠e ∧ (∀ x y, Q x y → Q y x) ∧ ex_shift Q a o N ∧
      (∀ x y, N x y → Q x a →
        (∃ b D, Bridge Q Q D ∧ D x b ∧ Aligned Q a b ∧ b≠o) ∧
        (∃ c T, Bridge Q Q T ∧ T y c ∧ Aligned Q a c)) ∧
      (∃ f D, sx_quiet Q a f ∧ Bridge Q Q D ∧ D f a ∧ co_trials Q a o D) ∧
      (∀ n, ∃ z, gr_past Q N o (n+1) z ∧ ¬ gr_past Q N o n z) ∧
      (∃ x, Radial Q a x ∧ N x x ∧ ∀ n y, gr_path N x n y → SameRow Q x y) ∧
      ¬ (∃ G b, sc_pair Q G G ∧ G a b ∧ Q a b) := by
  obtain ⟨a,N,ra,ne,sym,s,free,t,_,grow,still,_⟩ := mt_freeze h
  refine ⟨(uc_equivalent.mpr h).2,a,N,ra,ne,sym,s,cf_align sym s free t,t.2,grow,still,?_⟩
  intro orbit
  have g := cf_seed_of sym s (mt_origin sym s free t) t
  have clean := mt_clean h.1 h.2.1 h.2.2.1 h.2.2.2.1
  have shift := (pc_translate g).mp (((pc_static g).mp orbit).resolve_left (clean a))
  obtain ⟨x,_,xx,_⟩ := still
  obtain ⟨p,_,move⟩ := cf_translate g (ex_live_e sym s)
  obtain ⟨z,xz⟩ := p.total x
  exact move x z xz (shift x x z xx xz)

#print axioms pc_freeze
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
