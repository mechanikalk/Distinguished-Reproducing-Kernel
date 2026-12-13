import NativePencilOrbitPin

/-! Every nonzero vector has a perpendicular test. An origin-fixing parallel correspondence must preserve its silent class, hence the radial direction. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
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
variable {e f g i j k x y z w o a b c d r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}
variable (p : Spine Q e f o)
include p

theorem Spine.perp (nz : ¬ Origin Q z) : ∃ k, ¬ Origin Q k ∧ Same Q k o z := by
  obtain ⟨_,_,d,dz,rz⟩ := p.orbits.transitive z
  obtain ⟨_,df⟩ := d.right f
  exact ⟨_,fun hz => p.upright ((d.origin df).mp hz),
    d.flip.same df (p.bridge_pin d.flip) dz ((p.low _).mp rz)⟩

theorem Spine.on_ray (nk : ¬ Origin Q k) (nz : ¬ Origin Q z) (a : Same Q k o z)
    (r : Radial Q z w) : Same Q k o w := by
  intro t rt
  refine ⟨fun h => (p.origin t h).elim,fun hit => ?_⟩
  have nw : ¬ Origin Q w := fun g => g t hit
  have wz := (p.aligned_probe nz nw ⟨_,r,fun _ => Iff.rfl⟩ o k).mp (p.reciprocal_probe nk nz a)
  exact (p.origin t ((p.reciprocal_probe nw nk wz t rt).mpr hit)).elim

theorem Spine.radial_image (m : Generation.Parallel Q M) (mo : M o o) (mw : M z w)
    (nz : ¬ Origin Q z) : Aligned Q z w := by
  obtain ⟨_,nk,test⟩ := p.perp nz
  exact p.common_silent nk nz test ((m.compare nk mo mw).mp test)

theorem Spine.normalize (ra : Radial Q e a) (na : ¬ Origin Q a) :
    ∃ M, Generation.Parallel Q M ∧ M o o ∧ M e a := by
  obtain ⟨_,_,m,hz,mo,ma⟩ := p.scale _ ra na
  exact ⟨_,m,p.pin hz ▸ mo,ma⟩

#print axioms Spine.perp
#print axioms Spine.on_ray
#print axioms Spine.radial_image
#print axioms Spine.normalize
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
