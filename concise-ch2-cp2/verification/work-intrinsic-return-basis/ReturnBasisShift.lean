import DualChartEntry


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

/-- The shift only needs a single surviving pair in each occupied
    transverse row. No square or auxiliary motion is supplied. -/
def rb_shift (Q : X → X → Prop) (e o : X) :=
  ∃ M a, Generation.Parallel Q M ∧ M a o ∧ Q a e ∧ M o e ∧
    ∀ t, sx_quiet Q e t → (∃ x, Q x t) → ∃ u v, M u v ∧ Q u t ∧ Q v t

theorem rb_shift_live (sym : ∀ x y, Q x y → Q y x) (sh : rb_shift Q e o) :
    ¬ Origin Q e := by
  obtain ⟨_,a,_,_,ae,_⟩ := sh
  exact fun zero => zero _ (sym _ _ ae)

/-- Two points meeting the same row agree on the entire radial test there. -/
theorem rb_shift_meet (sym : ∀ x y, Q x y → Q y x)
    (xt : Q x t) (yt : Q y t) : Same Q t x y := by
  intro z rz
  rcases rz with rfl|h
  · exact ⟨fun _ => yt,fun _ => xt⟩
  exact ⟨fun xz => (h ⟨x,sym _ _ xt,sym _ _ xz⟩).elim,
    fun yz => (h ⟨y,sym _ _ yt,sym _ _ yz⟩).elim⟩

theorem rb_shift_row (sym : ∀ x y, Q x y → Q y x)
    (m : Generation.Parallel Q M)
    (hit : (∃ x, Q x t) → ∃ u v, M u v ∧ Q u t ∧ Q v t)
    (xy : M x y) : Q x t ↔ Q y t := by
  constructor
  · intro xt
    obtain ⟨u,v,uv,ut,vt⟩ := hit ⟨_,xt⟩
    have nt : ¬ Origin Q t := fun z => z _ (sym _ _ xt)
    exact ((m.compare nt uv xy).mp (rb_shift_meet sym ut xt) t (.inl rfl)).mp vt
  intro yt
  obtain ⟨u,v,uv,ut,vt⟩ := hit ⟨_,yt⟩
  have nt : ¬ Origin Q t := fun z => z _ (sym _ _ yt)
  exact ((m.compare nt uv xy).mpr (rb_shift_meet sym vt yt) t (.inl rfl)).mp ut

theorem rb_shift_step (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (sh : rb_shift Q e o)
    (turn : ∀ x, ∃ y D, sc_turn Q D ∧ D x y ∧ Aligned Q e y)
    (ax : AxisOrbit (sx_edges Q e o) e o) : sx_step Q e o := by
  have s := sx_graph sym zero (rb_shift_live sym sh)
  have orient := sc_orient s (sc_position s turn)
  obtain ⟨M,a,m,ao,ae,oe,one⟩ := sh
  refine ⟨M,a,m,ao,oe,ae,?_⟩
  intro k off nk x y xy t rt
  have quiet : sx_quiet Q e t := by
    intro w rw tw
    have kt := (s.radial _ _).mp rt
    have pk := fun z => nk ((s.origin _).mpr z)
    have pt : ¬ Origin (Links (sx_edges Q e o)) t := fun z => z w ((s _ _).mp tw)
    obtain ⟨_,_,pair,move⟩ := sc_orbit ((s.origin _).mp zero) ax orient pk pt
      (y:=t) ⟨_,kt,fun _ => Iff.rfl⟩
    obtain ⟨b,bw⟩ := pair.2.1.2.1 w
    obtain ⟨l,rl,row⟩ := (pair.2.1.2.2 bw e).mpr
      ⟨_,(s.radial _ _).mp rw,fun _ => Iff.rfl⟩
    exact (sc_transfer s).mp off _ rl (links_swap ((row k).mpr
      (links_swap ((pair.link move bw).mpr ((s _ _).mp tw)))))
  exact rb_shift_row sym m (one t quiet) xy

theorem rb_shift_of (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (sh : sc_shift Q e o)
    (turn : ∀ x, ∃ y D, sc_turn Q D ∧ D x y ∧ Aligned Q e y)
    (ax : AxisOrbit (sx_edges Q e o) e o) : rb_shift Q e o := by
  have s := sx_graph sym zero (sc_live sym sh)
  obtain ⟨M,a,m,ao,oe,ae,keep⟩ := sc_step sym zero sh (sc_position s turn) ax
  refine ⟨M,a,m,ao,ae,oe,?_⟩
  rintro t off ⟨x,xt⟩
  obtain ⟨y,xy⟩ := m.total x
  exact ⟨x,y,xy,xt,(keep t off (fun z => z x (sym _ _ xt)) x y xy t (.inl rfl)).mp xt⟩

#print axioms rb_shift
#print axioms rb_shift_live
#print axioms rb_shift_meet
#print axioms rb_shift_row
#print axioms rb_shift_step
#print axioms rb_shift_of
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
