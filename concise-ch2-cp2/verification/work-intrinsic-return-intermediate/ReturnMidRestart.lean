import ReturnMidInvariants
import ReturnMidBinary
import ReturnMidCommon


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

variable {R S T U V : X → X → Prop}

/-- Test whether each symmetric reassignment of columns has a loop or
    reproduces all the starting conditions on the reassigned incidence. -/
def mi_returns (Q : X → X → Prop) : Prop :=
  ∀ M, sc_pair Q M (Reverse M) →
    (∃ x, ProbeHit Q M x x) ∨ ∃ e f o, Start (ProbeHit Q M) e f o

theorem mi_anchor (st : Start Q e f o) : mi_antipodal Q := by
  obtain ⟨p,⟨z,v,zo,_,sum,hit⟩,_⟩ := presentation_iff.mp (start_iff.mp st)
  exact ⟨v,e,z,zo,sum,p.symmetric hit⟩

theorem mi_restart (du : Partners K L e f o) (m : sc_pair (Links K) M (Reverse M))
    (hit : mi_antipodal (ProbeHit (Links K) M)) :
    ∃ g i, Start (ProbeHit (Links K) M) g i o := by
  have r := datum_returns_at du.1
  obtain ⟨a,ea⟩ := m.1.1 e
  have l := mi_lift r m
  have norm := (mi_hyperbolic du l ea).mp ((mi_anti du m).mp hit)
  obtain ⟨U,_,g,h,_⟩ := mi_transport du l (mi_lift r (mi_id _)) ea
    (show e=e from rfl) norm (r.spine.unit_left (norm_square_fixed r.spine norm).1)
  have b : Bridge (Links K) (ProbeHit (Links K) M) (Reverse U) :=
    ⟨h.right,h.left,fun x y => (identity_probe _ _).symm.trans (h.flip.edge x y)⟩
  obtain ⟨p,anc,_⟩ := geometry r
  have sym : ∀ x y, Links K x y → Links K y x := fun _ _ => links_swap
  obtain ⟨u,eu⟩ := b.left e
  obtain ⟨v,fv⟩ := b.left f
  obtain ⟨z,oz⟩ := b.left o
  have eq := p.pin ((mi_origin m).mp ((b.origin oz).mp p.origin))
  subst z
  obtain ⟨ru,nu,_⟩ := script_sign_linked_read r (linked_reverse g) eu
  have da : DistinctAxis (ProbeHit (Links K) M) u := by
    intro x y rx row
    exact p.axis ((p.pencil ru nu x).mp ((mi_ray sym m).mp rx)) ((mi_rows sym m).mp row)
  have thin : Thin (ProbeHit (Links K) M) := fun k => p.thin ((mi_rows sym m).mp k)
  have t := across_transport p b eu fv oz da thin
  have st := dual_tests_start.mp (links_tests r.datum)
  exact ⟨u,v,start_iff.mpr ((commute_presents t).mpr ⟨ir_carry_push_anchor b eu anc,
    st.2.1.push b⟩)⟩

theorem mi_start_iff (du : Partners K L e f o) : mi_two (Links K) ↔ mi_returns (Links K) := by
  refine (mi_classify du).trans ?_
  constructor
  · intro h M m
    refine (h M m).imp (fun t => t) ?_
    intro hit
    obtain ⟨g,i,st⟩ := mi_restart du m hit
    exact ⟨g,i,o,st⟩
  intro h M m
  exact (h M m).imp (fun t => t) (fun ⟨_,_,_,st⟩ => mi_anchor st)

#print axioms mi_returns
#print axioms mi_anchor
#print axioms mi_restart
#print axioms mi_start_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
