import SymmetryTrackReduce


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

/-- Residual points have no contact on the first direction. -/
def sx_quiet (Q : X → X → Prop) (e x : X) :=
  ∀ t, Radial Q e t → ¬ Q x t

def sx_free (Q : X → X → Prop) (e : X) :=
  ∃ D x y, ProbeSymmetry Q D ∧ D e e ∧ D x y ∧ ¬ SameRow Q x y

theorem sx_free_of (p : Spine Q e f o) : sx_free Q e := by
  have k : PreservesProbes Q (Projective.pairing Q e) :=
    fun _ _ _ _ r => probe_pair p r
  obtain ⟨_,u,v,d,l,m,n⟩ := free_motion_of_spine p k e
  exact ⟨_,u,v,(probe_symmetry_iff p).mpr d,l,m,n⟩

local notation "L" => Links K

theorem sx_pinned (ho : Origin L o) (ax : AxisOrbit K e o)
    (d : ProbeSymmetry L D) (ee : D e e) (xy : D x y) : Same L e x y := by
  intro t rt
  rcases ax.1 t ⟨t,rt,fun _ => Iff.rfl⟩ with eq|⟨U,V,m,et⟩
  · subst t
    exact ⟨fun z => (ho x (links_swap z)).elim,fun z => (ho y (links_swap z)).elim⟩
  have hit := rl_probes (d.2.2 xy ee) m
  exact (m.probe_row et (fun _ => Iff.rfl)).symm.trans
    (hit.trans (m.probe_row et (fun _ => Iff.rfl)))

/-- Move one member of a displaced pair back to silence.
    The other gives a live point missed by the first direction. -/
theorem sx_hidden (ho : Origin L o) (ne : ¬ Origin L e) (ax : AxisOrbit K e o)
    (rot : Orient K e) (m : Generation.Parallel L M) (oe : M o e)
    (free : sx_free L e) : ∃ f, ¬ Origin L f ∧ sx_quiet L e f := by
  obtain ⟨D,x,y,d,ee,xy,sep⟩ := free
  obtain ⟨U,j,ox⟩ := rl_translate ho ne ax rot m oe x
  obtain ⟨f,fy⟩ := j.onto y
  have quiet := (j.compare ne ox fy).mpr (sx_pinned ho ax d ee xy)
  refine ⟨f,?_,fun t rt ft => ho t ((quiet t rt).mpr ft)⟩
  intro hf
  have fo := ax.pin ne hf
  subst f
  apply sep
  intro t
  have same (nt : ¬ Origin L t) := (j.compare nt ox fy).mp ident
  exact ⟨fun h => (same (fun z => z _ (links_swap h)) t (.inl rfl)).mp h,
    fun h => (same (fun z => z _ (links_swap h)) t (.inl rfl)).mpr h⟩

#print axioms sx_quiet
#print axioms sx_free
#print axioms sx_free_of
#print axioms sx_pinned
#print axioms sx_hidden
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
