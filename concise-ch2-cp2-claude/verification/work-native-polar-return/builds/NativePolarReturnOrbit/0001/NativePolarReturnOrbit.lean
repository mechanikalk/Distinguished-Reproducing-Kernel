import NativePolarReturnMotion

/-! Read the motion orbit by either the transverse pencil or just its accessible probes. -/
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

theorem MotionSketch.bottom (r : ImagePoint Q e o a) : Same Q f o a := by
  obtain ⟨_,j,u⟩ := d.launch.1
  rcases r with rfl|⟨_,m,mo,ma⟩
  · exact ident
  exact (m.compare d.upright mo ma).mp (j.along u)

theorem MotionSketch.silent (h : Same Q f o x) : Quiet Q f o x :=
  fun t r _ v => d.origin _ ((h t r).mpr v)

theorem MotionSketch.quiet (x : X) : ImagePoint Q e o x ↔ Quiet Q f o x := by
  refine ⟨fun r => d.silent (d.bottom r),fun h => ?_⟩
  obtain ⟨_,i,_,k⟩ := d.read x
  exact (k _ h ident).symm ▸ i

theorem MotionSketch.low (x : X) : ImagePoint Q e o x ↔ Same Q f o x :=
  ⟨d.bottom,fun s => (d.quiet x).mpr (d.silent s)⟩

theorem MotionSketch.unique (ia : ImagePoint Q e o a) (ib : ImagePoint Q e o b)
    (s : Same Q e a b) : a=b := by
  obtain ⟨_,_,_,k⟩ := d.read b
  exact (k a ((d.quiet a).mp ia) s).trans (k b ((d.quiet b).mp ib) ident).symm

theorem MotionSketch.pin (hx : Origin Q x) : x=o :=
  d.unique ((d.quiet x).mpr (fun _ _ _ => hx _)) (.inl rfl)
    (fun _ _ => ⟨fun t => (hx _ t).elim,fun t => (d.origin _ t).elim⟩)

theorem MotionSketch.pin_bridge (g : Bridge Q Q D) : D o o := by
  obtain ⟨_,t⟩ := g.left o
  exact d.pin ((g.origin t).mp d.origin) ▸ t

theorem MotionSketch.image (m : Generation.Parallel Q M) (mo : M o o) (mx : M x y)
    (rx : ImagePoint Q e o x) : ImagePoint Q e o y :=
  (d.low _).mpr ((m.compare d.upright mo mx).mp (d.bottom rx))

theorem MotionSketch.along (m : Slide Q f M) (mx : M x y) :
    ImagePoint Q e o x ↔ ImagePoint Q e o y :=
  (d.low x).trans (Iff.trans ⟨fun z => link z (m.along mx),
    fun z => link z (flip (m.along mx))⟩ (d.low y).symm)

#print axioms MotionSketch.bottom
#print axioms MotionSketch.silent
#print axioms MotionSketch.quiet
#print axioms MotionSketch.low
#print axioms MotionSketch.unique
#print axioms MotionSketch.pin
#print axioms MotionSketch.pin_bridge
#print axioms MotionSketch.image
#print axioms MotionSketch.along
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
