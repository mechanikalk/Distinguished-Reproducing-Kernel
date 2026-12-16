import NativeShearFeedback
import NativeShearScale

/-! The common scale is determined by tracking the displacement at each probe-equivalent pair. The unit can always serve as the first point of such a pair. -/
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

variable (p : Spine Q e f o)
include p

theorem deflect_iff : Deflect Q e x y w u ↔
    ∃ a v, Projective.pairing Q e w y a ∧ ProjectiveScale Q e a x v ∧ IntrinsicSum Q w v u := by
  refine ⟨?_,?_⟩
  · rintro ⟨_,_,pro,sc,add⟩
    exact ⟨_,_,(probe_pair p pro _).mpr (p.unit_pair sc.1),sc,add⟩
  rintro ⟨_,_,r,sc,add⟩
  exact ⟨_,_,(probe_equal p r (p.unit_pair r.1)).mpr rfl,sc,add⟩

theorem matched_unit (x y : X) : ∃ v, SameProbes Q x y e v := by
  obtain ⟨a,r,g,_⟩ := pair_value p x y
  obtain ⟨v,t⟩ := adjoint_exists p r
  obtain ⟨_,_,b,_⟩ := pair_value p e v
  exact ⟨v,(probe_equal p g b).mpr
    (adjoint_unique p (t.reverse p) (pair_hermitian p (p.unit_pair t.1) b))⟩

theorem follow_form (h : Follow Q e x y t) : Projective.form Q e true x y t := by
  obtain ⟨v,b⟩ := matched_unit p x y
  obtain ⟨z,r,s⟩ := h e v b
  obtain ⟨a,w,g,d,l⟩ := (deflect_iff p).mp r
  obtain ⟨k,step⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin (.inl rfl) g.1
  have plus := (p.incidence.projective_plus p.moves _ _ _).mpr step
  exact ⟨a,(probe_pair p b _).mpr g,fixed_scale p p.unit (add_scaled p d l plus) s ▸ plus⟩

theorem form_follow (h : Projective.form Q e true x y t) : Follow Q e x y t := by
  obtain ⟨a,k,l⟩ := h
  intro u v b
  obtain ⟨w,d⟩ := scale_full p k.1 u
  obtain ⟨z,m⟩ := sum_full p u w
  exact ⟨z,(deflect_iff p).mpr ⟨_,_,(probe_pair p b _).mp k,d,m⟩,add_scaled p d m l⟩

theorem relay_iff : Relay Q e x y w z ↔ Tangent Q e x y w z := by
  constructor
  · rintro ⟨u,h,b,t,r⟩
    obtain ⟨a,v,g,d,l⟩ := (deflect_iff p).mp b
    exact ⟨a,g,v,d,u,l,h,follow_form p t,r⟩
  rintro ⟨a,g,v,d,u,l,h,t,r⟩
  exact ⟨u,h,(deflect_iff p).mpr ⟨a,v,g,d,l⟩,form_follow p t,r⟩

#print axioms deflect_iff
#print axioms matched_unit
#print axioms follow_form
#print axioms form_follow
#print axioms relay_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
