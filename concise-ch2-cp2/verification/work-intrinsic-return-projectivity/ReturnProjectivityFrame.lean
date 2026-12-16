import ReturnProjectivityBound
import ReturnProjectivityQuiet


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

/-- Access the reference line with one motion per point. No
    simultaneous walks, return times or commutation checks. -/
def pj_axis (Q : X → X → Prop) (e o : X) :=
  ∀ a, Radial Q e a → a=o ∨
    (∃ M N, sc_pair Q M N ∧ M e a) ∧ ∀ b, SameRow Q a b → b=a

/-- A motion fixes the reference direction and every direction
    missed by its probes, while moving a direction among neighbours.
    There is no count of missed directions in this test. -/
def pj_support (Q : X → X → Prop) (e : X) :=
  ∃ M N, pj_pair Q M N ∧ pj_fixes Q M e ∧
    (∀ x, sx_quiet Q e x → pj_fixes Q M x) ∧
    ∃ b u, Q b e ∧ Q u e ∧ M b u ∧ ¬ Aligned Q b u

theorem pj_axis_of (st : Start Q e f o) : pj_axis Q e o := by
  intro a ra
  rcases rl_one_hit (sx_of_start st).2 ra with eq|⟨⟨M,N,h,ea⟩,pin⟩
  · exact .inl eq
  exact .inr ⟨⟨M,N,sc_basic h,ea⟩,pin⟩

theorem pj_axes (g : sc_base Q e o) (h : pj_axis Q e o) :
    AxisOrbit (sx_edges Q e o) e o := by
  obtain ⟨sym,_,zero,sh,_⟩ := g
  have ne := sc_live sym sh
  have s := sx_graph sym zero ne
  apply rl_axes_from _ ((s.origin o).mp zero) (fun z => ne ((s.origin e).mpr z))
  intro a ra
  rcases h a ((s.radial _ _).mpr ra) with eq|⟨⟨_,_,m,ea⟩,pin⟩
  · exact .inl eq
  exact .inr ⟨⟨_,_,sc_link sym s m,ea⟩,fun b row =>
    pin b fun t => (s a t).trans ((row t).trans (s b t).symm)⟩

/-- The displacement produces a live missed direction. The projective
    bound forces every other missed point onto that one line. -/
theorem pj_transverse (g : sc_base Q e o) (ax : pj_axis Q e o)
    (supp : pj_support Q e) (bound : pj_bound Q) :
    ∃ f, ¬ Origin Q f ∧ sx_quiet Q e f ∧ ∀ x, sx_quiet Q e x → Aligned Q f x := by
  obtain ⟨M,N,m,fe,keep,b,u,be,ue,bu,diff⟩ := supp
  obtain ⟨f,nf,ef⟩ := pj_quiet g be ue diff
  have axes := pj_axes g ax
  obtain ⟨sym,_,zero,sh,turn,_⟩ := g
  have ne := sc_live sym sh
  have s := sx_graph sym zero ne
  have step := sc_step sym zero sh (sc_position s turn) axes
  have away := (sx_reverse sym zero step ef nf).2
  refine ⟨f,nf,ef,?_⟩
  intro x q
  rcases bound M N m e f ne nf away fe (keep f ef) x (keep x q) with al|al|all
  · have ox : Origin Q x := fun y hit =>
      (sx_reverse sym zero step q (fun no => no y hit)).2 al
    exact ⟨_,zero_axis ox,fun _ => Iff.rfl⟩
  · exact al
  exact False.elim (diff (pj_carry m bu (all b)))

#print axioms pj_axis
#print axioms pj_support
#print axioms pj_axis_of
#print axioms pj_axes
#print axioms pj_transverse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
