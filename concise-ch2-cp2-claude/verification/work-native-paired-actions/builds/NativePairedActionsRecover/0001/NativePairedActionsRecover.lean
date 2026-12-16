import NativePairedActionsFrame
import NativePairedActionsReverse

/-! A nonzero axial projection has an actual incidence witness on the axis. The paired motions realize precisely the nonzero axial orbit. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
open Seed Direction Generation
open NativeIncidencePlane (Origin Radial Grid Same Corner Plus Times Opposite Conjugate AddPoint)
open PencilMoves (zero_axis product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o x y z w a b c d r s u v l t j k : X}

variable {K : X → X → X → Prop}

theorem datum_orbit (d : Datum K e f o) : Orbit K e o := by
  have p := d.spine
  intro x
  constructor
  · intro rx
    rcases p.split rx with zero|nx
    · exact .inl zero
    obtain ⟨M,N,a,mx,_⟩ := datum_reach d x rx nx
    exact .inr ⟨M,N,a,mx⟩
  · rintro (zero|⟨_,_,h,mx⟩)
    · exact zero_axis zero
    · exact p.parallel_axis h.rows h.left (.inl rfl) mx

theorem datum_frame (d : Datum K e f o) : Frame K e f o := by
  obtain ⟨p,a,_,_⟩ := datum_iff.mp d
  obtain ⟨_,u,_,ru,_,hit⟩ := a
  refine ⟨p.origin,⟨u,ru,hit⟩,fun _ => ⟨p.symmetric,p.symmetric⟩,
    (p.low e).mp (.inl rfl),?_,?_,d.1.2.2.2,d.1.2.2.1,datum_orbit d,
    fun _ _ => reverse_action d⟩
  · intro _ x r s h
    exact p.axis_unique r ((p.low x).mpr s) h
  · intro x
    obtain ⟨z,rz,h⟩ := p.read x
    rcases p.split rz with zero|nz
    · exact .inl (p.pin zero ▸ h)
    obtain ⟨_,j⟩ := adjoint_exists p rz
    obtain ⟨_,b,_,m,mo,mb,_,bz,_⟩ := axial_contact p (datum_iff.mp d).2.1 j nz
    have rb := p.parallel_axis m mo (.inl rfl) mb
    exact .inr ⟨b,rb,(h b rb).mp (p.symmetric bz)⟩

#print axioms datum_orbit
#print axioms datum_frame
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
