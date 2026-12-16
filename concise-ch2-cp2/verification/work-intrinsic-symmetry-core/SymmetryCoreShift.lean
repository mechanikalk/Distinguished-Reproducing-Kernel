import SymmetryCoreReciprocity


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

/-- A displacement has the same local motion everywhere. Each
    pair of successive positions is obtained from the pair at
    the origin by a parallel map. Only one witness per point. -/
def sc_shift (Q : X → X → Prop) (e o : X) :=
  ∃ M a, Generation.Parallel Q M ∧ M a o ∧ Q a e ∧ M o e ∧
    ∀ x, ∃ T y, Generation.Parallel Q T ∧ T o x ∧ T e y ∧ M x y

theorem sc_translate (p : Spine Q e f o) (a : X) :
    Generation.Parallel Q (IntrinsicSum Q a) := by
  have r := (sum_laws p).reversible
  exact ⟨r.total a,r.onto a,fun n u v =>
    ⟨fun s => r.compatible n ident s u v,r.back n u v⟩⟩

theorem sc_shift_of (st : Start Q e f o) : sc_shift Q e o := by
  have p := (start_iff.mp st).realizes.spine
  obtain ⟨c,a,zero,_,neg,ae⟩ := ((commute_presents p).mp (start_iff.mp st)).1
  obtain rfl := p.pin zero
  have unit := (sum_laws p).reversible.zero p.origin
  refine ⟨_,a,sc_translate p e,PolarSpectral.polar_spectral_swap p neg,ae,(unit e).2,?_⟩
  intro x
  obtain ⟨y,xy⟩ := (sc_translate p e).total x
  exact ⟨_,_,sc_translate p x,(unit x).2,PolarSpectral.polar_spectral_swap p xy,xy⟩

theorem sc_live (sym : ∀ x y, Q x y → Q y x) (sh : sc_shift Q e o) :
    ¬ Origin Q e := by
  obtain ⟨_,a,_,_,ae,_⟩ := sh
  exact fun z => z _ (sym _ _ ae)

theorem sc_step (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (sh : sc_shift Q e o) (rot : RawOrient (sx_edges Q e o) e)
    (ax : AxisOrbit (sx_edges Q e o) e o) : sx_step Q e o := by
  have s := sx_graph sym zero (sc_live sym sh)
  obtain ⟨M,a,m,ao,ae,oe,all⟩ := sh
  refine ⟨M,a,m,ao,oe,ae,?_⟩
  intro k h nk x y xy
  have off : sx_quiet Q k e := (sc_transfer s).mpr
    (sc_reverse ((s.origin _).mp zero) ax (sc_orient s rot)
      (fun z => nk ((s.origin _).mpr z)) ((sc_transfer s).mp h))
  have same : Same Q k o e := fun t rt =>
    ⟨fun v => (zero t v).elim,fun v => (off t rt v).elim⟩
  obtain ⟨T,u,g,ox,eu,xu⟩ := all x
  have ux := (g.compare nk ox eu).mp same
  have uy := (m.compare nk xu xy).mp ident
  exact fun t rt => (ux t rt).trans (uy t rt)

#print axioms sc_shift
#print axioms sc_translate
#print axioms sc_shift_of
#print axioms sc_live
#print axioms sc_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
