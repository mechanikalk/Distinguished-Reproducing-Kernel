import NativeRelationalFrameAccess

/-! Saturation at the constant row pins the unit. Detection at the origin translates to row equality across the axis and removes a global separation hypothesis. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational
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

variable (d : Generates K e f o)
include d

theorem Generates.bottom (r : Radial (KernelEdges K) e a) : Same (KernelEdges K) f o a := by
  rcases d.access r with rfl|⟨_,_,m,t⟩
  · exact ident
  · exact (m.rows.compare d.upright m.left t).mp d.transverse

theorem Generates.unique (ra : Radial (KernelEdges K) e a)
    (s : SameRow (KernelEdges K) a x) : a=x := by
  rcases ra with rfl|none
  · exact (pin_unit d.returned d.1.1 (fun _ u => (d.1.2.1 _ _ u).2) s).symm
  · have rx : Radial (KernelEdges K) e x :=
      .inr fun ⟨v,b,c⟩ => none ⟨v,b,(s _).mpr c⟩
    exact d.2.2.2.1 _ _ (.inr none) rx (fun t _ => s t)

theorem Generates.motion (ra : Radial (KernelEdges K) e a) :
    ∃ M, Generation.Parallel (KernelEdges K) M ∧ M o a := by
  rcases d.access ra with rfl|v
  · exact ⟨_,(action_id K a).rows,rfl⟩
  · exact radial_motion d.slide v

theorem Generates.distinguish (ra : Radial (KernelEdges K) e a)
    (h : Same (KernelEdges K) f o x) (s : Same (KernelEdges K) e a x) : a=x := by
  obtain ⟨_,u,b⟩ := d.motion ra
  exact d.unique ra (detects_row d.2.2.2.2.1 d.symm d.origin d.unit d.upright u b s
    (link (flip (d.bottom ra)) h))

theorem Generates.low (x : X) : Radial (KernelEdges K) e x ↔ Same (KernelEdges K) f o x := by
  refine ⟨d.bottom,fun h => ?_⟩
  obtain ⟨_,r,s⟩ := d.read x
  exact d.distinguish r h s ▸ r

theorem Generates.orbit : Orbit K e o := by
  intro x
  refine ⟨fun rx => (d.access rx).imp (fun h : x=o => h.symm ▸ d.origin) id,?_⟩
  rintro (h|⟨_,_,j,t⟩)
  · exact zero_axis h
  · exact (d.low _).mpr ((j.rows.compare d.upright j.left t).mp d.transverse)

theorem Generates.reach : Reach K e o := by
  intro a ra na
  obtain ⟨_,_,h,t⟩ := ((d.orbit a).mp ra).resolve_left na
  exact ⟨_,_,h,t,fun b u => d.distinguish ra ((h.rows.compare d.upright h.left u).mp d.transverse)
    ((h.rows.compare d.unit t u).mp ident)⟩

#print axioms Generates.bottom
#print axioms Generates.unique
#print axioms Generates.motion
#print axioms Generates.distinguish
#print axioms Generates.low
#print axioms Generates.orbit
#print axioms Generates.reach
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational
