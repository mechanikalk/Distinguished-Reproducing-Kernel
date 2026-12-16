import ReturnExposureSeparation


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

/-- Every comparison can be made with the same first input. The
    second input may depend on the comparison. -/
def ev_cover (Q : X → X → Prop) (e : X) :=
  ∀ x y, ∃ v, ev_link Q x y e v

/-- One unit reading is unambiguous. The other input may be any point. -/
def ev_unit (Q : X → X → Prop) (e : X) :=
  ∃ b, ∀ z, Radial Q e z → ev_link Q e b z b → z=e

theorem ev_outside (g : sc_base Q e o) (ax : pj_axis Q e o) (pin : ev_unit Q e) :
    ∃ b, ¬ Aligned Q e b := by
  obtain ⟨b,s⟩ := pin
  refine ⟨b,fun a => ?_⟩
  have be : ev_link Q e b e e := fun _ h => h.2.1 e b e (ev_axial g ax a)
  have ob : ev_link Q o b b b := by
    intro A h
    refine h.1 o b b ?_
    intro k q t rt
    exact ⟨fun r => (g.2.2.1 _ r).elim,fun r => (q t rt r).elim⟩
  have eq := s o (zero_axis g.2.2.1) (ev_trans be (ev_trans (ev_flat Q e b) (ev_reverse ob)))
  exact sc_live g.1 g.2.2.2.1 (eq ▸ g.2.2.1)

/-- Test a comparison by whether simultaneous silence on the
    reference line forces alignment. This is invariant under either
    change, even before any arithmetic has been reconstructed. -/
theorem ev_quiet_test (g : sc_base Q e o) (ax : pj_axis Q e o) :
    ev_test Q (fun x y => sx_quiet Q e x → sx_quiet Q e y → Aligned Q x y) := by
  refine ⟨?_,?_,fun _ _ _ _ _ => ⟨_,.inl rfl,fun _ => Iff.rfl⟩⟩
  · intro x y u s old qu qy
    exact ev_alignment g ax s (old (fun t rt hit => qu t rt ((s e qy t rt).mp hit)) qy)
  intro x y v s old qx qv
  exact total_aligned_flip (ev_alignment g ax s (total_aligned_flip
    (old qx (fun t rt hit => qv t rt ((s e qx t rt).mp hit)))))

theorem ev_transverse (g : sc_base Q e o) (ax : pj_axis Q e o) (all : ev_cover Q e)
    (a : sx_quiet Q e x) (b : sx_quiet Q e y) : Aligned Q x y := by
  obtain ⟨_,r⟩ := all x y
  have ne := sc_live g.1 g.2.2.2.1
  exact ev_reverse r _ (ev_quiet_test g ax)
    (fun q => (ne ((ev_anisotropy g ax e).mp q)).elim) a b

/-- One reference and one reproducible unit force a transverse
    direction and exhaust all the remaining silent points. -/
theorem ev_plane (g : sc_base Q e o) (ax : pj_axis Q e o)
    (all : ev_cover Q e) (pin : ev_unit Q e) :
    ∃ i, Spine Q e i o ∧ Anchor Q e := by
  obtain ⟨_,off⟩ := ev_outside g ax pin
  obtain ⟨f,nf,ef⟩ := ev_off g ax off
  have reach : sx_reach Q e f :=
    fun x => (g.2.2.2.2.2 x).imp id (fun h => ev_transverse g ax all ef h)
  have axes := pj_axes g ax
  obtain ⟨sym,thin,zero,sh,turn,_⟩ := g
  have s := sx_graph sym zero (sc_live sym sh)
  have rot := sc_position s turn
  obtain ⟨M,a,m,ao,oe,ae,keep⟩ := sc_step sym zero sh rot axes
  have sl : Slide Q f M := ⟨m,fun {x y} => keep f ef nf x y⟩
  exact sc_spine sym zero thin s axes rot sl oe ao ae reach

#print axioms ev_cover
#print axioms ev_unit
#print axioms ev_outside
#print axioms ev_quiet_test
#print axioms ev_transverse
#print axioms ev_plane
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
