import PairReflectPanel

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


theorem px_entry (same : ∀ x y, Same (Links K) i x y ↔ Same (Links K) f x y) (a b z : X) :
    JointEntry K e i o a b z ↔ JointEntry K e f o a b z := by
  have shift (M : X → X → Prop) : Slide (Links K) i M ↔ Slide (Links K) f M :=
    ⟨fun m => ⟨m.toParallel,fun h => (same _ _).mp (m.along h)⟩,
      fun m => ⟨m.toParallel,fun h => (same _ _).mpr (m.along h)⟩⟩
  exact exists_congr fun _ => exists_congr fun M =>
    and_congr Iff.rfl (and_congr (shift M) Iff.rfl)

theorem px_stop (same : ∀ x y, Same (Links K) i x y ↔ Same (Links K) f x y) (t : X) :
    JointStop K e i o t ↔ JointStop K e f o t := by
  have proj (x y u v : X) : JointProjection K e i o x y u v ↔ JointProjection K e f o x y u v :=
    exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
      and_congr (px_entry same _ _ _) (and_congr (px_entry same _ _ _) Iff.rfl)
  have trip (x y u z : X) : RoundTrip K e i o x y u z ↔ RoundTrip K e f o x y u z :=
    exists_congr fun _ => and_congr (proj _ _ _ _) (proj _ _ _ _)
  refine exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => and_congr ?_ Iff.rfl
  exact ⟨fun h P init step => h P init (fun _ _ _ _ _ prev a b c =>
    step _ _ _ _ _ prev a b ((trip _ _ _ _).mp c)),
    fun h P init step => h P init (fun _ _ _ _ _ prev a b c =>
      step _ _ _ _ _ prev a b ((trip _ _ _ _).mpr c))⟩

theorem px_read (r : ReturnsAt K e f o) (gi : Grid (Links K) e f o d i)
    (ni : ¬ Origin (Links K) i) (nd : ¬ Origin (Links K) d) (x y z : X) :
    JointRead K e i o x y z ↔ JointRead K e f o x y z := by
  have same := px_height r.spine gi ni
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr (px_entry same _ _ _) (and_congr (px_stop same _)
      (and_congr (px_entry same _ _ _) (px_track r gi ni nd _ _ _ _)))

/-- The full equation survives any nonzero rescaling along
    the transverse line. This transfer makes no choice of a swap. -/
theorem px_rescale (r : ReturnsAt K e f o) (gi : Grid (Links K) e f o d i)
    (ni : ¬ Origin (Links K) i) (nd : ¬ Origin (Links K) d) : OrbitEquation K e i o := by
  have same := px_height r.spine gi ni
  have var (x y : X) : Variation K e f x y ↔ Variation K e i x y :=
    or_congr Iff.rfl (and_congr Iff.rfl (same x y).symm)
  have ch (x y : X) : ChainAt K e f x y ↔ ChainAt K e i x y :=
    ⟨fun h P step => h P (fun a b ab => step a b ((var a b).mp ab)),
     fun h P step => h P (fun a b ab => step a b ((var a b).mpr ab))⟩
  intro x y z
  exact (r.2 x y z).trans (exists_congr fun _ => exists_congr fun _ =>
    and_congr (ch _ _) (and_congr (ch _ _) (px_read r gi ni nd _ _ _).symm))

#print axioms px_entry
#print axioms px_stop
#print axioms px_read
#print axioms px_rescale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
