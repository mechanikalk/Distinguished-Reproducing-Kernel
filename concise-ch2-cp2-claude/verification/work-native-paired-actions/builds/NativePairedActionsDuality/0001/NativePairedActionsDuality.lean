import NativePairedActionsScan

/-! Evaluate the scan before proving commutativity. The projective form and its cube appear only on the output side of the theorem. -/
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

theorem scan_dual (p : Spine Q e f o) : Agree (Scan Q e) (Dual Q e true) := by
  intro x y z
  obtain ⟨h,rh,form,only⟩ := form_value p true x y
  obtain ⟨u,hh⟩ := p.product rh rh
  obtain ⟨w,uh⟩ := p.product (product_axis hh) rh
  have atH : Scan Q e x y z ↔ z=w := by
    obtain ⟨_,pair,add⟩ := form
    exact scan_value p pair ((p.incidence.projective_plus p.moves _ _ _).mp add) hh uh
  have mul := p.incidence.projective_times p.moves
  refine atH.trans ⟨?_,?_⟩
  · rintro rfl
    exact ⟨_,form,u,(mul _ _ _).mpr hh,(mul _ _ _).mpr uh⟩
  · rintro ⟨b,g,c⟩
    obtain rfl := only b g
    obtain ⟨_,sq,cu⟩ := (show Cube Q e _ z from c)
    obtain rfl := p.incidence.rays.single ((mul _ _ _).mp sq) hh
    exact p.incidence.rays.single ((mul _ _ _).mp cu) uh

theorem scan_row (p : Spine Q e f o) : ConstantRow (Scan Q e) o e := by
  intro y
  have re := (depth_unit p).radial
  have g : Projective.pairing Q e o y o :=
    ⟨zero_axis p.origin,fun _ _ _ => ⟨fun h => (p.origin _ h).elim,fun h => (p.origin _ h).elim⟩⟩
  exact (scan_value p g ((Seed.moves p.incidence p.moves).plus_zero re p.origin)
    (p.unit_right re) (p.unit_right re)).mpr rfl

#print axioms scan_dual
#print axioms scan_row
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
