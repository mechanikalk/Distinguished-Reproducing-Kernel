import NativeStateSymmetryDual

/-! At the origin both forms have value e. A spread reading there records exactly a candidate conjugate of e, before any anchor is assumed. -/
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


theorem origin_signed_form (p : Spine Q e f o) (sign : Bool) (x : X) :
    Projective.form Q e sign o x e := by
  cases sign
  · have ops := Seed.moves p.incidence p.moves
    exact ⟨o,origin_pair p x,(p.incidence.projective_plus p.moves _ _ _).mpr
      (ops.commute p.origin (ops.plus_zero (.inl rfl) p.origin))⟩
  · exact origin_form p x

theorem origin_spread_iff (p : Spine Q e f o) (sign : Bool) (t : X) :
    spread Q e sign o o t ↔ Projective.star Q e e t := by
  have form := origin_signed_form p sign o
  have mul := p.incidence.projective_times p.moves
  have one : Projective.times Q e e e e := (mul _ _ _).mpr (p.unit_left (.inl rfl))
  have den : Projective.denom Q e sign o o e := ⟨e,form,e,form,one⟩
  constructor
  · rintro ⟨_,d,h,r,inv,a,fm,b,s,c,prod,out,_⟩
    obtain ⟨_,_,_,dn⟩ := denom_value p sign o o
    obtain rfl := (dn _ h).trans (dn _ den).symm
    obtain ⟨_,_,_,fn⟩ := form_value p sign o o
    obtain rfl := (fn _ fm).trans (fn _ form).symm
    have ri := (mul _ _ _).mp inv
    obtain rfl := p.incidence.rays.single (p.unit_left (product_axes ri).2) ri
    obtain rfl := p.incidence.rays.single ((mul _ _ _).mp prod) (p.unit_left s.2.1)
    exact p.incidence.rays.single (p.unit_right s.2.1) ((mul _ _ _).mp out) ▸ s
  · intro s
    obtain ⟨q,w⟩ := (Seed.moves p.incidence p.moves).solve p.origin s.2.1 (.inl rfl)
    exact ⟨q,e,den,e,one,e,form,t,s,t,(mul _ _ _).mpr (p.unit_left s.2.1),
      (mul _ _ _).mpr (p.unit_right s.2.1),(p.incidence.projective_plus p.moves _ _ _).mpr w⟩

theorem origin_star (p : Spine Q e f o) {sign : Bool} (h : spread Q e sign o o e) :
    Projective.star Q e e e :=
  (origin_spread_iff p sign e).mp h

theorem origin_quadrance (p : Spine Q e f o) {sign : Bool} (h : quadrance Q e sign o o o) :
    spread Q e sign o o e := by
  obtain ⟨t,m⟩ := h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,sub⟩ := id m
  have ops := Seed.moves p.incidence p.moves
  have eq := ops.single p.origin (ops.plus_zero sub.1 p.origin)
    ((p.incidence.projective_plus p.moves _ _ _).mp sub)
  exact ⟨o,eq ▸ m⟩

#print axioms origin_signed_form
#print axioms origin_spread_iff
#print axioms origin_star
#print axioms origin_quadrance
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
