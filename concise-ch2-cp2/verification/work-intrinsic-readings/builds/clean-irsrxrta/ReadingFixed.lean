import ReadingOrder
import ReadingRational
import ReadingMotion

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
variable {Y : Type} {R : Y → Y → Prop} {l m j' p q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {d g k s : X}

namespace Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

/- No action on numerical labels, no order, and no return time is
   supplied to a motion. Its only data are on the incidence structure. -/
def MovesFrame (Q : X → X → Prop) (e f : X) :=
  ∃ r : NativeIncidenceDiagram.Relabel Q Q,
    r.send e=e ∧ r.send f=f ∧ ∃ z, r.send z≠z

/- On a contact of two self-reading points it suffices to distinguish
   one end by its signed-ratio balls. Which end may depend on the pair. -/
def Distinguishes (Q : X → X → Prop) (e : X) (A : X → X → X → Prop) :=
  ∀ x y, Reading A x x → Reading A y y → Q x y → Determines Q e x ∨ Determines Q e y

theorem pinned_real (h : FactorGeometry Q e f o) (g : RowGraph Q e f o A)
    (d : Distinguishes Q e A) (r : NativeIncidenceDiagram.Relabel Q Q)
    (re : r.send e=e) : ∀ x, Reading A x x → r.send x=x := by
  have p := h.spine
  have move {z} (rz : Radial Q e z) : Radial Q e (r.send z) :=
    re ▸ (r.radial e z).mp rz
  have keep {z} (rz : Radial Q e z) (u : Determines Q e z) : r.send z=z :=
    u _ (move rz) (rigid_ratio p r re)
  intro x rx
  have ax := (reading_self_iff h g).mp rx
  rcases p.split ax.1 with z|nz
  · exact (p.pin ((r.origin _).mp z)).trans (p.pin z).symm
  obtain ⟨y,ay,edge,only⟩ := spine_real_polar p h.anchor ax nz
  rcases d x y rx ((reading_self_iff h g).mpr ay) edge with a|b
  · exact keep ax.1 a
  have fy := keep ay.1 b
  exact only _ (move ax.1) (fy ▸ (r.respects x y).mp edge)

theorem moving_still (h : FactorGeometry Q e f o) (g : RowGraph Q e f o A)
    (motion : MovesFrame Q e f) (d : Distinguishes Q e A) : StillReal Q f A := by
  obtain ⟨r,re,rf,moved⟩ := motion
  exact ⟨r,rf,moved,pinned_real h g d r re⟩

theorem full_distinguishes (d : DualTests Q e f o) (g : RowGraph Q e f o A)
    (b : Basis.Full Q e f i) : Distinguishes Q e A := by
  have h := d.1.geometry
  have ab : Abelian Q e f := dilation_order h.spine h.anchor d.2
  obtain ⟨act,test,keep⟩ := full_readings d g b
  obtain ⟨twin,cov,_,sep,_⟩ := readings_force d g act test keep
  have m₀ := twin_mobile d twin
  intro x y a k edge
  have ax := (reading_self_iff h g).mp a
  have ay := (reading_self_iff h g).mp k
  exact (cov x y ax.1 ay.1 edge).imp (fun v => reached_determines h g ab m₀ sep v a)
    (fun v => reached_determines h g ab m₀ sep v k)

/- The other direction recovers the return period and the order
   statement, in addition to the entire relation-valued limit law. -/
theorem frame_iff (d : DualTests Q e f o) (g : RowGraph Q e f o A) :
    MovesFrame Q e f ∧ Distinguishes Q e A ∧ Recurrent Q e A ∧ Contacts Q e A ↔
    ∃ i, Basis.Full Q e f i := by
  constructor
  · rintro ⟨motion,dist,v,w⟩
    exact (readings_iff d g).mp ⟨moving_still d.1.geometry g motion dist,v,w⟩
  rintro ⟨i,b⟩
  obtain ⟨r,re,rf,moved,_⟩ := (full_order d g b).1
  exact ⟨⟨r,re,rf,moved⟩,full_distinguishes d g b,(full_readings d g b).2⟩

#print axioms MovesFrame
#print axioms Distinguishes
#print axioms pinned_real
#print axioms moving_still
#print axioms full_distinguishes
#print axioms frame_iff
end Readings
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
