import NativePolarReturnDisjoint
import NativePolarReturnOblique
import NativePolarReturnConverse

/-! Reconstruct the radial line and the earlier sketch from comparisons with moving probes. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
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
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

variable (d : MotionSketch Q e f o)
include d

theorem MotionSketch.axis_iff (x : X) : ImagePoint Q e o x ↔ Radial Q e x := by
  refine ⟨d.radial,?_⟩
  rintro (rfl|no)
  · exact image_self _ _ _
  apply (d.quiet x).mpr
  intro k rk ik hit
  have nx : ¬ ImagePoint Q e o x := fun v => (d.quiet x).mp v k rk ik hit
  obtain ⟨_,cross,eq⟩ := d.oblique (fun a _ b => d.split_pair a b) nx
  obtain ⟨t,g⟩ := d.launch.2
  obtain ⟨u,l,r⟩ := cross t k
  exact no ⟨u,d.symm _ _ ((l e (.inl rfl)).mp (d.symm _ _ g)),(eq _ _ r).mpr hit⟩

theorem MotionSketch.distinct : DistinctAxis Q e := by
  intro x y rx h
  have ix := (d.axis_iff x).mpr rx
  have iy := (d.quiet y).mpr (fun t r i g => (d.quiet x).mp ix t r i ((h t).mp g))
  exact d.unique iy ix (fun t _ => h t)

theorem MotionSketch.detects : Detects Q e f := by
  intro x n
  have b := (d.quiet x).mpr (fun _ r _ => n _ (.inr r))
  have eq := d.unique b (.inl rfl) (fun t r => ⟨fun h => (n t (.inl r) h).elim,
    fun h => (d.origin t h).elim⟩)
  exact eq.symm ▸ d.origin

theorem MotionSketch.pencil_data : PencilSketch Q e f o := by
  refine ⟨d.origin,d.unit,fun r => d.reverse ((d.axis_iff _).mpr r),d.distinct,d.detects,
    d.exchange,?_,d.launch.1,?_,?_⟩
  · intro x
    obtain ⟨_,_,g,t,r,s⟩ := d.orbits x
    exact ⟨_,_,g,t,d.radial r,s⟩
  · intro x
    obtain ⟨_,s,k,_⟩ := d.read x
    exact ⟨_,d.radial s,k⟩
  intro a r n
  exact ((d.axis_iff _).mpr r).resolve_left (fun h => n (h.symm ▸ d.origin))

theorem MotionSketch.spine : Spine Q e f o := d.pencil_data.spine

theorem MotionSketch.start : Start Q e f o := d.respond.start d.spine

omit d in
theorem motion_start_iff : MotionSketch Q e f o ↔ Start Q e f o :=
  ⟨MotionSketch.start,motion_converse⟩

#print axioms MotionSketch.axis_iff
#print axioms MotionSketch.distinct
#print axioms MotionSketch.detects
#print axioms MotionSketch.pencil_data
#print axioms MotionSketch.spine
#print axioms MotionSketch.start
#print axioms motion_start_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
