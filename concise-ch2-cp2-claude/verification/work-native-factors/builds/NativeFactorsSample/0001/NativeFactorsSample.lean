import NativeFactorsRegular

/-! Regularity detects every contact using the exterior construction alone. No commutation, seed uniqueness or cubic formula is used. -/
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

theorem zero_record (p : Spine Q e f o) (a : Anchor Q e) (x y : X) :
    Recorded Q e f x y o ↔ Q x y := by
  obtain ⟨_,rd,w,_⟩ := form_value p true x y
  constructor
  · rintro ⟨_,_,l,r,t⟩
    rcases p.split rd with z|n
    · exact (contact_level p a w).mpr (p.pin z)
    exact (regular_rank p w n l r (exterior_rank p ((exterior_iff p _ _ _).mpr t) p.origin)).elim
  exact fun k => (volume_recorded p a _ _ _).mp (chart_pole p ((contact_level p a w).mp k ▸ w))

variable (h : FactorGeometry Q e f o)
include h

theorem FactorGeometry.contact (x y : X) :
    LiftTable Q e f o x y o ↔ Q x y :=
  let p := h.spine
  let a := h.anchor
  (lift_volume p a _ _ _).trans ((volume_recorded p a _ _ _).trans (zero_record p a x y))

theorem FactorGeometry.reproduces : Equivalent (Touches (LiftTable Q e f o) o) Q :=
  fun x y => ⟨fun b => b.elim (h.contact _ _).mp
    (fun k => h.spine.symmetric ((h.contact _ _).mp k)),fun k => .inl ((h.contact _ _).mpr k)⟩

theorem FactorGeometry.sample : ChartSample Q e f o := by
  have p := h.spine
  have eq (x y : X) := (volume_recorded p h.anchor x y o).trans (zero_record p h.anchor x y)
  exact ⟨chart_base p,fun y => ⟨e,chart_seed p (generated_stable _ _ _).seed y⟩,
    fun y k => p.origin _ ((eq _ _).mp k),fun _ _ k => (eq _ _).mp k⟩

#print axioms zero_record
#print axioms FactorGeometry.contact
#print axioms FactorGeometry.reproduces
#print axioms FactorGeometry.sample
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
