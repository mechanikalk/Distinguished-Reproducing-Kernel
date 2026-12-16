import NativeProjectiveBalanceOrigin

/-! One edge supplies a constant row. Growth on the observed part of a single column determines its label and identifies the normalizing incidence. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance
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

variable (d : Partial K e f o)
include d

theorem Partial.row : ConstantRow K o e := by
  obtain ⟨_,_,_,_,_,r⟩ := d.1.meeting
  obtain ⟨a,b⟩ := d.constant r
  exact a ▸ b ▸ r

theorem Partial.stop : ∃ t, K e e t :=
  let ⟨t,h,_⟩ := d.2.2 o (zero_axis d.spine.origin) e (d.row e)
  ⟨t,h⟩

theorem Partial.anchor : Generation.Anchor (KernelEdges K) e := by
  have p := d.spine
  have m := Seed.moves p.incidence p.moves
  obtain ⟨x,r,hit⟩ := d.1.meeting
  obtain ⟨_,_,k,row⟩ := id hit
  obtain ⟨h,s⟩ := m.sum_exists p.origin (.inl rfl) r
  have hz := (d.zero_iff s k).mp ((d.constant row).1.symm ▸ p.origin)
  obtain rfl := p.pin hz
  exact ⟨_,x,p.origin,r,((join_iff p).mpr (m.commute p.origin s)).2.2.2,hit⟩

theorem Partial.readings :
    Agree (ReadQ K) (Projective.quadrance (KernelEdges K) e true) ∧
    Agree (ReadS K) (Projective.spread (KernelEdges K) e true) :=
  extract_readings d.spine d.anchor d.row (fun _ _ r => (d.constant r).2)

theorem Partial.normalized : Normalized (KernelEdges K) e f o :=
  Polar.normalized d.spine d.anchor

#print axioms Partial.row
#print axioms Partial.stop
#print axioms Partial.anchor
#print axioms Partial.readings
#print axioms Partial.normalized
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance
