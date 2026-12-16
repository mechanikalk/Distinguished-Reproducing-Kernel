import NativePairedActionsDuality
import NativePairedActionsOrigin

/-! An occupied comparison at the first mark forces normalization. Empty cells away from the constant row are allowed. No orbit coverage of probe classes is used to extract either reading. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

def Sound (K : X → X → X → Prop) (e f o : X) :=
  Marked K e f o ∧ Coherent K

theorem Sound.spine (d : Sound K e f o) : Spine (KernelEdges K) e f o := d.1.1.spine

theorem Sound.value (d : Sound K e f o) (x y z : X) (g : K x y z) :
    Scan (KernelEdges K) e x y z := by
  obtain ⟨v,h⟩ := d.1.2
  exact d.2 x y z g v e h

theorem Sound.functional (d : Sound K e f o) : Functional K := by
  intro x y z w k l
  obtain ⟨_,_,_,one⟩ := scan_total d.spine x y
  exact (one _ (d.value _ _ _ k)).trans (one _ (d.value _ _ _ l)).symm

theorem Sound.constant (d : Sound K e f o) (z : X) (h : ConstantRow K x z) : x=o ∧ z=e :=
  ⟨d.spine.pin (constant_origin d.1.1 d.value h),constant_unit d.1.1 d.value h⟩

theorem Sound.row (d : Sound K e f o) : ConstantRow K o e := by
  obtain ⟨_,h⟩ := d.1.2
  exact (d.constant _ h).1 ▸ h

theorem Sound.anchor (d : Sound K e f o) : Anchor (KernelEdges K) e := by
  have p := d.spine
  have m := Seed.moves p.incidence p.moves
  obtain ⟨a,ra,hit⟩ := d.1.1.meeting
  obtain ⟨_,_,k,row⟩ := id hit
  obtain rfl := (d.constant _ row).1
  obtain ⟨h,s⟩ := m.sum_exists p.origin (depth_unit p).radial ra
  obtain ⟨_,sq⟩ := p.product s.1 s.1
  obtain ⟨_,cu⟩ := p.product (product_axis sq) s.1
  have eq := (scan_value p (p.unit_pair ra) s sq cu).mp (d.value _ _ _ k)
  have hz := (p.split s.1).resolve_right fun n =>
    p.product_nonzero (p.product_nonzero n n sq) n cu (eq ▸ p.origin)
  obtain rfl := p.pin hz
  exact ⟨_,a,p.origin,ra,((join_iff p).mpr (m.commute p.origin s)).2.2.2,hit⟩

theorem Sound.normalized (d : Sound K e f o) : Normalized (KernelEdges K) e f o :=
  Polar.normalized d.spine d.anchor

theorem Sound.readings (d : Sound K e f o) :
    Agree (ReadQ K) (Projective.quadrance (KernelEdges K) e true) ∧
    Agree (ReadS K) (Projective.spread (KernelEdges K) e true) :=
  extract_readings d.spine d.anchor d.row (fun _ _ h => (d.constant _ h).2)

theorem Sound.reread (d : Sound K e f o) :
    Agree (Reread K) (Scan (KernelEdges K) e) := by
  intro x y z
  refine ⟨fun h => h o e d.row,fun s _ _ t => ?_⟩
  exact (d.constant _ t).2.symm ▸ s

#print axioms Sound
#print axioms Sound.spine
#print axioms Sound.value
#print axioms Sound.functional
#print axioms Sound.constant
#print axioms Sound.row
#print axioms Sound.anchor
#print axioms Sound.normalized
#print axioms Sound.readings
#print axioms Sound.reread
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
