import ReflectEntry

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
variable {B : X → X → X} {k s : X}

namespace MotionTest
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


/- Two linked actions sharing a single input-output pair away from
   the origin agree on their unit images. The two sides determine each
   other on the axis through preservation of incidence. -/
theorem nonzero_input (p : Spine Q e f o) (x : X) : Origin Q x ∨ ¬Origin Q x := by
  obtain ⟨a,b,g⟩ := p.cover x
  rcases p.split g.1 with za|na
  · rcases p.split g.2.1 with zb|nb
    · obtain rfl := p.pin za
      obtain rfl := p.pin zb
      have row := p.labels g (p.row_zero (zero_axis p.origin))
      exact .inl (fun t h => p.origin t ((row t).mp h))
    right
    intro z
    obtain rfl := p.pin z
    obtain ⟨_,eq⟩ := p.incidence.coords p.moves g (p.row_zero (zero_axis p.origin)) (fun _ => Iff.rfl)
    exact nb (eq.symm ▸ p.origin)
  right
  intro z
  obtain rfl := p.pin z
  obtain ⟨eq,_⟩ := p.incidence.coords p.moves g (p.row_zero (zero_axis p.origin)) (fun _ => Iff.rfl)
  exact na (eq.symm ▸ p.origin)

theorem pin_image (p : Spine (Links K) e f o) (g : LinkedPair K M N)
    (me : M e a) (mx : M x u) : ProjectiveScale (Links K) e a x u :=
  move_scale p g.parallel (g.fixes p.origin p.pin) me mx

theorem pin_left (p : Spine (Links K) e f o) (g : LinkedPair K M N) (h : LinkedPair K U V)
    (nz : ¬ Origin (Links K) x) (mx : M x u) (ux : U x u) (me : M e a) (ue : U e b) :
    a=b :=
  fixed_scale p nz (pin_image p g me mx) (pin_image p h ue ux)

theorem pin_rows (p : Spine (Links K) e f o) (g : LinkedPair K M N) (h : LinkedPair K U V)
    (me : M e a) (ue : U e a) (mx : M x u) (ux : U x v) :
    SameRow (Links K) u v := by
  obtain ⟨_,_,gx⟩ := p.cover x
  obtain ⟨_,_,c,d,gu⟩ := scaled_axes p gx (pin_image p g me mx)
  obtain ⟨_,_,c',d',gv⟩ := scaled_axes p gx (pin_image p h ue ux)
  obtain rfl := p.incidence.rays.single c c'
  obtain rfl := p.incidence.rays.single d d'
  exact p.labels gu gv

theorem pin_other (d : DualTests (Links K) e f o) (g : LinkedPair K M N) (h : LinkedPair K U V)
    (me : M e a) (ue : U e a) (ne : N e b) (ve : V e c) : b=c := by
  have p := d.1.geometry.spine
  obtain ⟨_,t,_,rt,_,te⟩ := d.1.geometry.anchor
  obtain ⟨z,tz⟩ := g.1.1 t
  obtain ⟨w,tw⟩ := h.1.1 t
  have rb := (pin_image p g.swap ne ne).1
  have rc := (pin_image p h.swap ve ve).1
  have rz := p.parallel_axis g.parallel (g.fixes p.origin p.pin) rt tz
  have eq := pin_rows p g h me ue tz tw
  exact Marks.unique d rz rb rc (.inl ((g.link tz ne).mp te))
    (.inl ((eq c).mpr ((h.link tw ve).mp te)))

theorem pin_right (d : DualTests (Links K) e f o) (g : LinkedPair K M N) (h : LinkedPair K U V)
    (nz : ¬ Origin (Links K) x) (mx : N x u) (ux : V x u) (me : M e a) (ue : U e b) :
    a=b := by
  obtain ⟨c,nc⟩ := g.2.1.1 e
  obtain ⟨k,vk⟩ := h.2.1.1 e
  obtain rfl := pin_left d.1.geometry.spine g.swap h.swap nz mx ux nc vk
  exact pin_other d g.swap h.swap nc vk me ue

#print axioms nonzero_input
#print axioms pin_image
#print axioms pin_left
#print axioms pin_rows
#print axioms pin_other
#print axioms pin_right
end MotionTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
