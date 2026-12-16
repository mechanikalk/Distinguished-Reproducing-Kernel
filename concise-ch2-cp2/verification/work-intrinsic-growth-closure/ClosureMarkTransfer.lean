import ClosureMarkPanel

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


/-- A trial and its reconstructed spine suffice for changing the
    transverse coordinate. No prior return at this mark is used. -/
theorem cm_read (p : Spine (Links K) e f o) (w : Trial K e f o) (gi : Grid (Links K) e f o d i)
    (ni : ¬ Origin (Links K) i) (nd : ¬ Origin (Links K) d) (x y z : X) :
    JointRead K e i o x y z ↔ JointRead K e f o x y z := by
  have same := px_height p gi ni
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr (px_entry same _ _ _) (and_congr (px_stop same _)
      (and_congr (px_entry same _ _ _) (cm_track p w gi ni nd _ _ _ _)))


theorem cm_transfer (p : Spine (Links K) e f o) (w : Trial K e f o)
    (gi : Grid (Links K) e f o d i) (ni : ¬ Origin (Links K) i)
    (nd : ¬ Origin (Links K) d) (g : OrbitEquation K e i o) : ReturnsAt K e f o := by
  have same := px_height p gi ni
  have var (x y : X) : Variation K e i x y ↔ Variation K e f x y :=
    or_congr Iff.rfl (and_congr Iff.rfl (same x y))
  have ch (x y : X) : ChainAt K e i x y ↔ ChainAt K e f x y :=
    ⟨fun h P step => h P (fun a b ab => step a b ((var a b).mp ab)),
     fun h P step => h P (fun a b ab => step a b ((var a b).mpr ab))⟩
  refine ⟨w,?_⟩
  intro x y z
  exact (g x y z).trans (exists_congr fun _ => exists_congr fun _ =>
    and_congr (ch _ _) (and_congr (ch _ _) (cm_read p w gi ni nd _ _ _)))

theorem cm_partner_same (pi : Partner K f i) (x y : X) :
    Same (Links K) i x y ↔ Same (Links K) f x y := by
  obtain ⟨_,_,m,fi⟩ := pi
  exact ⟨fun h _ rt => total_on_line h (total_on_axis (linked_reverse m) fi
      ⟨_,rt,fun _ => Iff.rfl⟩),
    fun h _ rt => total_on_line h (total_on_axis m fi ⟨_,rt,fun _ => Iff.rfl⟩)⟩

/-- A trial on the same transverse orbit inherits the given equation. -/
theorem cm_reframe (g : OrbitEquation K e i o) (s : Productive K e i o)
    (ne : ¬ Origin (Links K) e) (addr : ∀ x, Address K e x)
    (w : Trial K e f o) (pi : Partner K f i) : ReturnsAt K e f o := by
  obtain ⟨M,m,oe⟩ := s.slides
  have same := cm_partner_same pi
  have sl : Slide (Links K) f M := ⟨m.toParallel,fun h => (same _ _).mp (m.along h)⟩
  have site := w.site ne (g.thin s) (fun x y h k => g.joint h ((same x y).mpr k)) sl oe addr
  have p := site.spine sl oe ne
  have ni := pi.live p.upright
  obtain ⟨a,d,gi⟩ := p.cover i
  have ao := p.silent gi.1 (link ((p.vertical i).mpr pi.aligned) (flip gi.2.2.1))
  subst a
  have nd : ¬ Origin (Links K) d := by
    intro hd
    have eq := p.pin hd
    subst d
    exact ni ((p.incidence.strip _ _ _ p.origin gi).symm ▸ p.origin)
  exact cm_transfer p w gi ni nd g

#print axioms cm_read
#print axioms cm_transfer
#print axioms cm_partner_same
#print axioms cm_reframe
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
