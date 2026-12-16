import NativeTableResponseSummand
import NativeTableResponseUnit

/-! The same reference area for opposite rows forces both orders of multiplication to agree. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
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

theorem flat_comm (h : Flat Q e f) : Abelian Q e f := by
  intro b k l bk
  have m := Seed.moves p.incidence p.moves
  obtain ⟨rb,rk⟩ := product_axes bk
  obtain ⟨a,la⟩ := m.solve p.origin (product_axis bk) (zero_axis p.origin)
  obtain ⟨n,bn⟩ := m.solve p.origin rb (zero_axis p.origin)
  have ra := ((p.incidence.projective_plus p.moves _ _ _).mpr la).2.1
  have rn := ((p.incidence.projective_plus p.moves _ _ _).mpr bn).2.1
  obtain ⟨_,ka⟩ := p.product rk ra
  obtain ⟨_,kb⟩ := p.product rk rb
  obtain ⟨_,kn⟩ := p.product rk rn
  obtain ⟨_,kl⟩ := p.product rk (product_axis bk)
  obtain ⟨_,nk⟩ := p.product rn rk
  have al := m.commute p.origin la
  have first := flat_value p h bk al ka kb
  have second := flat_value p h nk (p.right_dist bn bk nk (p.times_zero_left rk)) kl kn
  have zero := linear p al bn (p.left_dist al ka kl (p.times_zero_right rk))
    (p.left_dist bn kb kn (p.times_zero_right rk)) first second
  exact m.cancel p.origin zero al ▸ kb

theorem abelian_flat (a : Anchor Q e) (c : Abelian Q e f) : Flat Q e f := by
  intro x y s
  have m := Seed.moves p.incidence p.moves
  have one : Radial Q e e := .inl rfl
  have ee := (p.incidence.projective_times p.moves _ _ _).mpr (p.unit_left one)
  have val : Dual Q e true x y e :=
    ⟨e,⟨o,silent_pair p s,(p.incidence.projective_plus p.moves _ _ _).mpr
      (m.plus_zero one p.origin)⟩,e,ee,ee⟩
  exact (agrees_uniform p a c (fun _ _ _ => Iff.rfl)).2 x y e e f val (unit_area p)

theorem flat_iff (a : Anchor Q e) : Flat Q e f ↔ Abelian Q e f :=
  ⟨flat_comm p,abelian_flat p a⟩

#print axioms flat_comm
#print axioms abelian_flat
#print axioms flat_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
