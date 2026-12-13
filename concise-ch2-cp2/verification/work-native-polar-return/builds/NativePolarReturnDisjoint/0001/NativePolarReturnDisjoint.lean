import NativePolarReturnOrbit

/-! On the motion orbit, a pencil equality off the diagonal propagates by translation and changes of scale. A common incidence makes that propagation impossible. -/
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

theorem MotionSketch.transfer (ia : ImagePoint Q e o a) :
    ∃ M, Generation.Parallel Q M ∧ M o a := by
  rcases ia with rfl|⟨_,m,_,ma⟩
  · exact ⟨_,unchanged Q,rfl⟩
  obtain ⟨_,j,u⟩ := d.launch.1
  exact ⟨_,chain_parallel j.toParallel m,e,u,ma⟩

theorem MotionSketch.split_pair (ia : ImagePoint Q e o a) (ix : ImagePoint Q e o x) :
    a=x ∨ ¬ CommonNeighbor Q a x := by
  obtain ⟨_,j,ja⟩ := d.transfer ia
  obtain ⟨y,jx⟩ := j.onto x
  have iy := (d.low y).mpr ((j.compare d.upright ja jx).mpr (link (flip (d.bottom ia)) (d.bottom ix)))
  rcases iy with hy|⟨_,n,no,ny⟩
  · subst y
    exact .inl (d.unique ia ix ((j.compare d.unit ja jx).mp ident))
  right
  rintro ⟨t,h,k⟩
  have nt : ¬ Origin Q t := fun z => z a (d.symm _ _ h)
  have same : Same Q t a x := by
    intro w rw
    exact ⟨fun g => (rw.resolve_right (fun miss => miss ⟨a,d.symm _ _ h,d.symm _ _ g⟩)) ▸ k,
      fun g => (rw.resolve_right (fun miss => miss ⟨x,d.symm _ _ k,d.symm _ _ g⟩)) ▸ h⟩
  have zero := (n.compare nt no ny).mpr ((j.compare nt ja jx).mpr same)
  have stop : Same Q t o a := by
    rcases ia with z|⟨_,m,mo,ma⟩
    · exact z.symm ▸ (ident : Same Q t o o)
    exact (m.compare nt mo ma).mp zero
  exact d.origin t ((stop t (.inl rfl)).mpr h)

theorem MotionSketch.radial (ix : ImagePoint Q e o x) : Radial Q e x :=
  d.split_pair (image_self Q e o) ix

#print axioms MotionSketch.transfer
#print axioms MotionSketch.split_pair
#print axioms MotionSketch.radial
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
