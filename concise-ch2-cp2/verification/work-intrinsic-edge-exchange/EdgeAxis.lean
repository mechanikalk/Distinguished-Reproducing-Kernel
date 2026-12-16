import PathEntry

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l j' q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace EdgeTest
open Driven
open ActionFrame (Active Focus Branches finite_branches single active_frame local_return of_function again twin_step)
open SymReturn
open ExtensionTest
open OrbitTest
open SymmetryTest
open RankTest
open MotionTest
open ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

variable {F : X → X → X}

/- Fixing one phase fixes every printed value. A meeting is unique,
   so the correspondence fixes the endpoint as well. -/
theorem fixed_meeting (r : ReturnsAt K e f o) (h : ActionFrame.Focus K e o)
    (d : Bridge (Links K) (Links K) D) (de : D e e)
    (gi : Generator (Links K) e i) (di : D i i)
    (run : PairedRun (Links K) e f U) (hit : Intersects (Links K) e U x)
    (dx : D x y) : x=y := by
  have t := r.source.diagonal.tests
  have tr := (MotionTest.trace_iff t).mpr ((axis_run t).mpr run)
  obtain ⟨j,k,s,q,pr⟩ := tr.1
  have dj := bridge_generators t d de gi di ((generator_edge t).mpr ⟨k,s,q⟩)
  exact Escape.at_most_one t ((germ_iff r).mp (ActionFrame.regular r h)) run hit (bridge_intersects r.spine d de dj s.1 pr dx hit)

/- One endpoint of each incident pair is a meeting. The fixed
   endpoint determines the other by radial incidence. -/
theorem phase_fixed (r : ReturnsAt K e f o) (h : ActionFrame.Focus K e o)
    (d : Bridge (Links K) (Links K) D) (de : D e e)
    (gi : Generator (Links K) e i) (di : D i i) :
    ∀ {x y}, Radial (Links K) e x → D x y → x=y := by
  intro x y rx dx
  have p := r.spine
  rcases p.split rx with z|nz
  · exact (p.pin z).trans (p.pin ((d.origin dx).mp z)).symm
  obtain ⟨v,rv,t⟩ := Marks.total r.source.diagonal.tests rx
  have edge := t.resolve_right (fun pair => nz pair.1)
  rcases ActionFrame.coverage r h rx rv edge with ⟨U,run,hit⟩|⟨U,run,hit⟩
  · exact fixed_meeting r h d de gi di run hit dx
  obtain ⟨w,dw⟩ := d.left v
  obtain rfl := fixed_meeting r h d de gi di run hit dw
  exact print_neighbour p rx (push_radial p d de dx rx) edge ((d.edge dx dw).mp edge)

/- The image of one generator determines the action on the entire
   axis. In the second case composition with the mirror fixes it. -/
theorem axis_action (r : ReturnsAt K e f o) (h : ActionFrame.Focus K e o) (g : Corresponds D K K) :
    (∀ {x y}, Radial (Links K) e x → D x y → x=y) ∨
    (∀ {x y}, Radial (Links K) e x → D x y → Adjoint (Links K) e f x y) := by
  have p := r.spine
  obtain ⟨d,de⟩ := (graph_iff r).mp g
  obtain ⟨_,tr⟩ := ActionFrame.report_trace h
  obtain ⟨i,k,s,q,_⟩ := tr.1
  have gi := (generator_edge r.source.diagonal.tests).mpr ⟨k,s,q⟩
  obtain ⟨j,di⟩ := d.left i
  rcases phase_options r gi (graph_phase r g gi di) with eq|ij
  · exact .inl (phase_fixed r h d de gi (eq ▸ di))
  obtain ⟨b,be⟩ := (graph_iff r).mp (g.chain (mirror_graph r).1)
  have back : Chain D (Twin (Links K) e f) i i := ⟨j,di,adjoint_motion p (ij.reverse p)⟩
  right
  intro x y rx dx
  obtain ⟨z,yz⟩ := adjoint_exists p (push_radial p d de dx rx)
  have same := phase_fixed r h b be gi back rx ⟨y,dx,adjoint_motion p yz⟩
  exact same.symm ▸ yz.reverse p

/- A single action works uniformly over the whole state type. -/
theorem move_emissions (r : ReturnsAt K e f o) (h : ActionFrame.Focus K e o) {Z : Type} {emit mate : Z → X}
    (paired : ∀ z, Projective.star (Links K) e (emit z) (mate z))
    (D : X → X → Prop) (d : Corresponds D K K) :
    ∃ send : Z → X, ∀ z, D (emit z) (send z) := by
  have p := r.spine
  have b := ((graph_iff r).mp d).1
  rcases EdgeTest.axis_action r h d with fixed|star
  · refine ⟨emit,fun z => ?_⟩
    obtain ⟨y,dy⟩ := b.left (emit z)
    exact (fixed (paired z).1 dy).symm ▸ dy
  refine ⟨mate,fun z => ?_⟩
  obtain ⟨y,dy⟩ := b.left (emit z)
  have adj := (conjugate_iff p r.source.diagonal.tests.1.geometry.anchor).mp
    ((projective_star_iff p).mp (paired z))
  exact adjoint_unique p (star (paired z).1 dy) adj ▸ dy

#print axioms fixed_meeting
#print axioms phase_fixed
#print axioms axis_action
#print axioms move_emissions

end EdgeTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
