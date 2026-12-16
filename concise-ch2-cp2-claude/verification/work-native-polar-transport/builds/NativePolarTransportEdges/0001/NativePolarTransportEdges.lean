import NativePolarTransportMirror
import NativePolarTransportLabels
import NativePolarTransportLiftMetric

/-! Descend the edge tests through the projection of flags. The reciprocal test uses the intrinsic sum of the kernel-edge relation, transported by its own incidence bridge. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
open Seed Direction Generation
open NativeIncidencePlane (Origin Radial Grid Same Corner Plus Times Opposite Conjugate AddPoint)
open PencilMoves (zero_axis product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o x y z w a b c d r s u v l t j k : X}

variable {Y : Type} {π : Y → X} {i j' : Y} {K : X → X → X → Prop}

variable (l : Lift Q e π)
include l

theorem Lift.constant : ConstantRow (Table K π) i j' ↔ ConstantRow K (π i) (π j') :=
  l.every fun _ => Iff.rfl

theorem Lift.kernel_edges : KernelEdges (Table K π) i j' ↔ KernelEdges K (π i) (π j') :=
  l.witness fun _ => l.witness fun _ => and_congr Iff.rfl l.constant

theorem Lift.kernel_bridge (K : X → X → X → Prop) :
    Bridge (KernelEdges (Table K π)) (KernelEdges K) (fun x y => π x=y) := by
  refine ⟨fun _ => ⟨_,rfl⟩,l.onto,?_⟩
  rintro _ _ _ _ rfl rfl
  exact l.kernel_edges

theorem Lift.negative_edges : NegativeEdges (Table K π) i j' ↔ NegativeEdges K (π i) (π j') := by
  have d := l.kernel_bridge K
  exact l.witness fun _ => l.witness fun _ =>
    and_congr (d.origin rfl) (and_congr (d.intrinsic rfl rfl rfl) l.kernel_edges)

theorem Lift.pole : Pole (Table K π) ↔ Pole K :=
  l.witness fun _ => l.witness fun _ => and_congr l.constant l.kernel_edges

theorem Lift.table_edges : TableEdges (Table K π) i j' ↔ TableEdges K (π i) (π j') :=
  or_congr (and_congr l.pole l.negative_edges) (and_congr (not_congr l.pole) l.kernel_edges)

omit l
variable (p : Spine Q e f o) (a : Anchor Q e)
include p a

theorem dual_on_flags (s : Bool) :
    Agree (Dual (FlagPlane Q e f) (east p) s) (Table (Dual Q e s) Flag.point) :=
  fun _ _ _ => (flag_lift p).dual p (a:=east p) (b:=north p) (c:=center p) rfl rfl rfl a s

variable (c : Abelian Q e f)
include c

theorem dual_edges : Equivalent Q (KernelEdges (Dual Q e true)) := by
  have l := flag_lift p
  have d := flag_drawing p a c
  have m := (planar_iff.mp d.plane).mobile d.spine.origin
  intro x y
  obtain ⟨u,rfl⟩ := l.onto x
  obtain ⟨v,rfl⟩ := l.onto y
  exact (m.panel.direct_edges u v).trans (((dual_on_flags p a true).edges u v).trans l.kernel_edges)

theorem table_edges (s : Bool) : Equivalent Q (TableEdges (Dual Q e s)) := by
  have l := flag_lift p
  have d := flag_drawing p a c
  have m := (planar_iff.mp d.plane).mobile d.spine.origin
  intro x y
  obtain ⟨u,rfl⟩ := l.onto x
  obtain ⟨v,rfl⟩ := l.onto y
  exact (m.panel.table_edges s u v).trans (((dual_on_flags p a s).table u v).trans l.table_edges)

#print axioms Lift.constant
#print axioms Lift.kernel_edges
#print axioms Lift.kernel_bridge
#print axioms Lift.negative_edges
#print axioms Lift.pole
#print axioms Lift.table_edges
#print axioms dual_on_flags
#print axioms dual_edges
#print axioms table_edges
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
