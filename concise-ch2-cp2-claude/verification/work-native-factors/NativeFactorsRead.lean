import NativeFactorsColumn
import NativeFactorsSeparate

/-! The column conditions imply reach along the pivot, equality on the quiet fibres and recognition of all radial probes. None of these steps uses rotations. -/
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

variable (h : ColumnTest Q e f o) (ho : Origin Q o)
  (sy : ∀ {x y}, Q x y → Q y x) (ax : ExchangeAxes Q e f)
include h ho sy ax

theorem ColumnTest.separates : Distinguished Q e f o :=
  distinguish_local ho (fun t => sy t) ax h.read (h.low ho (fun t => sy t) ax)
    (h.pin ho (fun t => sy t) ax)

theorem ColumnTest.reach (low : Same Q f o x) : ImagePoint Q e o x ∧ Radial Q e x := by
  obtain ⟨a,i,r⟩ := h.read x
  exact (h.pin ho (fun t => sy t) ax x a low i r).symm ▸
    (show ImagePoint Q e o a ∧ Radial Q e a from ⟨i,r.1⟩)

theorem ColumnTest.resolve : Resolve Q e f o := by
  have lo := h.low ho (fun t => sy t) ax
  intro x
  obtain ⟨a,i,r⟩ := h.read x
  have m := orbit_match r
  refine ⟨a,i,?_,?_⟩
  · intro y ry
    rcases (h.reach ho (fun t => sy t) ax (lo y ry)).1 with rfl|w
    · exact ⟨fun v => (ho _ (sy v)).elim,fun v => (ho _ (sy v)).elim⟩
    exact m _ ry w
  intro b k l
  exact h.separates ho (fun t => sy t) ax b a (.inl k) r.1
    (fun _ t _ v => ho _ ((lo _ r.1 _ t).mpr v)) i
      (fun _ t g => (l _ t).trans (m _ t g).symm)

theorem ColumnTest.quiet (q : Quiet Q f o x) : ImagePoint Q e o x := by
  obtain ⟨_,i,_,k⟩ := h.resolve ho (fun t => sy t) ax x
  exact (k _ q ident).symm ▸ i

theorem ColumnTest.spine (rot : Rotation Q e o) : Spine Q e f o := by
  have d : MotionCore Q e f o :=
    ⟨ho,fun _ => sy,ax,rot,h.resolve ho (fun t => sy t) ax⟩
  obtain ⟨_,⟨_,_,_,r,m,u,t⟩,_⟩ := h.pole ho
  exact zero_shift_spine d (h.active ho (fun t => sy t))
    ⟨.inl rfl,r.1,zero_axis ho,_,m,u,t⟩

#print axioms ColumnTest.separates
#print axioms ColumnTest.reach
#print axioms ColumnTest.resolve
#print axioms ColumnTest.quiet
#print axioms ColumnTest.spine
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
