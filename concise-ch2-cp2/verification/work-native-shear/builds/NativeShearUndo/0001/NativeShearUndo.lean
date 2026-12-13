import NativeShearScale
import NativeShearSound

/-! A shear is undone by the opposite coefficient. A nonzero dilation is undone by its left inverse. -/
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

theorem undo_scale (p : Spine Q e f o) (sa : ProjectiveScale Q e a x u)
    (na : ¬ Origin Q a) : ∃ b, Radial Q e b ∧ ¬ Origin Q b ∧ ProjectiveScale Q e b u x := by
  obtain ⟨_,rb,nb,_,inv,_⟩ := p.two_sided_inverse sa.1 na
  obtain ⟨_,_,gx⟩ := p.cover x
  obtain ⟨_,_,m,n,gu⟩ := scaled_axes p gx sa
  exact ⟨_,rb,nb,(p.incidence.projective_scale p.moves _ _ _).mpr
    ⟨rb,_,_,_,_,gu,p.inverse_undo inv m,p.inverse_undo inv n,gx⟩⟩

theorem undo_sum (p : Spine Q e f o) (add : Plus Q e f a b c) (neg : Plus Q e f b k o) :
    Plus Q e f c k a := by
  have m := Seed.moves p.incidence p.moves
  have ra := ((p.incidence.projective_plus p.moves _ _ _).mpr add).1
  have rk := ((p.incidence.projective_plus p.moves _ _ _).mpr neg).2.1
  have ao := m.plus_zero ra p.origin
  exact p.plus_medial add (m.commute p.origin (m.plus_zero rk p.origin)) ao neg ao

theorem column_reverse (p : Spine Q e f o) (h : AlongColumn Q e x y u) :
    AlongColumn Q e u y x := by
  obtain ⟨_,_,gx⟩ := p.cover x
  obtain ⟨_,_,gy⟩ := p.cover y
  obtain ⟨_,_,_,_,_,ka,kb,ax,by',gu⟩ := column_axes p gx gy h
  obtain ⟨t,neg⟩ := (Seed.moves p.incidence p.moves).solve p.origin
    (product_axes ka).1 (zero_axis p.origin)
  have rt := ((p.incidence.projective_plus p.moves _ _ _).mpr neg).2.1
  obtain ⟨w,sc⟩ := scale_full p rt y
  obtain ⟨_,_,ta,tb,gw⟩ := scaled_axes p gy sc
  have l := p.right_dist neg ka ta (p.times_zero_left gy.1)
  have r := p.right_dist neg kb tb (p.times_zero_left gy.2.1)
  exact ⟨t,w,sc,(p.incidence.intrinsic_sum p.moves u w x).mp
    ⟨_,_,_,_,_,_,gu,gw,undo_sum p ax l,undo_sum p by' r,gx⟩⟩

#print axioms undo_scale
#print axioms undo_sum
#print axioms column_reverse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
