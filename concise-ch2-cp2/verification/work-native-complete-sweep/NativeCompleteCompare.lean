import NativeCompleteProjection
import NativeCompleteValues

/-! Read the projected unit and its residual directly. No division or metric appears in these two readers. -/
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
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}


variable {M N D : X → X → Prop} {h : X} {B W : X → Prop} {A : X → X → X → X → Prop}

def Returned (Q : X → X → Prop) (e f o x y s : X) :=
  BackProjection Q e f o x y e s

def Residual (Q : X → X → Prop) (e f o x y q : X) :=
  ∃ s, Returned Q e f o x y s ∧ Radial Q e q ∧ IntrinsicSum Q s q e

def ProjectionTable (Q : X → X → Prop) (e f o : X) (K : X → X → X → Prop) :=
  Agree K (Returned Q e f o) ∨ Agree K (Residual Q e f o)

theorem returned_spread (p : Spine Q e f o) (a : Anchor Q e) (c : Abelian Q e f)
    (x y s : X) : Returned Q e f o x y s ↔ ShearSpread Q e f o x y s := by
  refine (back_projection p a c x y e s).trans ?_
  constructor
  · rintro ⟨v,h,m⟩
    have t := (panel_product p c).mp m
    exact p.incidence.rays.single (p.unit_left (product_axes t).2) t ▸ h
  intro h
  obtain ⟨_,_,g,_⟩ := back_value p a x y (show Radial Q e e from .inl rfl)
  have r := (product_axes (projection_scale p a c g h)).2
  exact ⟨s,h,(panel_product p c).mpr (p.unit_left r)⟩

theorem residual_quadrance (p : Spine Q e f o) (a : Anchor Q e) (c : Abelian Q e f)
    (x y q : X) : Residual Q e f o x y q ↔ ShearQuadrance Q e f o x y q := by
  have spread := returned_spread p a c x y
  have meter := shear_metric p a c (row_factor p a) x y
  have add := p.incidence.projective_plus p.moves
  constructor
  · rintro ⟨s,back,rq,shift⟩
    obtain ⟨v,val⟩ := (spread s).mp back
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,minus⟩ := (meter _ _).mp val
    have eq := (Seed.moves p.incidence p.moves).cancel p.origin
      ((add _ _ _).mp minus) ((add _ _ _).mp ⟨minus.1,rq,.inl rfl,shift⟩)
    exact ⟨s,eq ▸ val⟩
  rintro ⟨s,val⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,minus⟩ := (meter _ _).mp val
  exact ⟨s,(spread _).mpr ⟨_,val⟩,minus.2.1,minus.2.2.2⟩

theorem projection_table (p : Spine Q e f o) (a : Anchor Q e) (c : Abelian Q e f) :
    ProjectionTable Q e f o K ↔ ShearGraph Q e f o K := by
  constructor
  · rintro (g|g)
    · exact .inr fun x y s => (g x y s).trans (returned_spread p a c x y s)
    exact .inl fun x y q => (g x y q).trans (residual_quadrance p a c x y q)
  rintro (g|g)
  · exact .inr fun x y q => (g x y q).trans (residual_quadrance p a c x y q).symm
  exact .inl fun x y s => (g x y s).trans (returned_spread p a c x y s).symm

#print axioms Returned
#print axioms Residual
#print axioms ProjectionTable
#print axioms returned_spread
#print axioms residual_quadrance
#print axioms projection_table
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
