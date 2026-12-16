import NativeSignedMeasuresBoundary

/-! The marked unit condition can be read as preservation of that mark by the projective adjoint. The converse needs only one axial test. -/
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
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

variable (p : Spine Q e f o)
include p

theorem star_contact (h : Projective.star Q e e e) : ContactUnit Q e := by
  obtain ⟨z,neg⟩ := (half_turn p).1.total e
  have g := (half_iff p e z).mp neg
  obtain ⟨u,hu,tu⟩ := (half_turn p).2.1
  have r := p.parallel_axis (half_turn p).1 (p.pin hu ▸ tu) (.inl rfl) neg
  have hit := (h.2.2 z r).mpr ⟨z,(p.incidence.projective_times p.moves _ _ _).mpr (p.unit_right r),
    o,p.origin,.inl rfl,r,zero_axis p.origin,g⟩
  exact ⟨_,z,half_turn p,neg,p.symmetric hit⟩

theorem contact_star : ContactUnit Q e ↔ Projective.star Q e e e := by
  refine ⟨fun c => ?_,star_contact p⟩
  have u := axial_normal p (.inl rfl) ((contact_iff p).mp c)
  exact (projective_star_iff p).mpr (adjoint_conjugate p u (adjoint_unit p))

theorem measured_diagonal (u : Anchor Q e) {sign : Bool}
    (d : Projective.domain Q e sign x x) : metric Q e sign x x o e := by
  obtain ⟨_,_,⟨b,den,r,inv,_⟩,_⟩ := metric_on_domain p u d
  obtain ⟨h,v,k,w,m⟩ := id den
  obtain ⟨_,_,_,single⟩ := form_value p sign x x
  obtain rfl := (single _ v).trans (single _ w).symm
  have star := (projective_star_iff p).mpr (adjoint_conjugate p u (form_hermitian p v v))
  have add := (Seed.moves p.incidence p.moves).plus_zero (.inl rfl) p.origin
  exact ⟨b,den,r,inv,h,v,h,star,b,m,inv,(p.incidence.projective_plus p.moves _ _ _).mpr add⟩

#print axioms star_contact
#print axioms contact_star
#print axioms measured_diagonal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
