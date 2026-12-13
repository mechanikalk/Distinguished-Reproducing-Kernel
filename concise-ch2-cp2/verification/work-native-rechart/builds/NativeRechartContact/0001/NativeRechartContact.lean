import NativeTransposeDual

/-! Moving the second input adds its pairing to the compact form.
The anchor identifies contact with the zero of that sum. -/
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

theorem add_second (s : IntrinsicSum Q y v w) (l : Projective.pairing Q e x y a)
    (r : Projective.pairing Q e x v b) (t : Plus Q e f a b c) :
    Projective.pairing Q e x w c := by
  obtain ⟨_,ry,h,_⟩ := pair_value p y x
  obtain ⟨_,rv,k,_⟩ := pair_value p v x
  obtain ⟨_,sum⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin ry rv
  obtain ⟨_,_,j,_⟩ := pair_value p x w
  have g := pair_hermitian p (add_first p s h k sum) j
  exact adjoint_unique p g (Adjoint.add p (pair_hermitian p h l) (pair_hermitian p k r) sum t) ▸ j

theorem form_translation (h : Projective.form Q e true x y a)
    (t : Projective.pairing Q e x v b) (s : IntrinsicSum Q y v w)
    (k : Plus Q e f a b c) : Projective.form Q e true x w c := by
  obtain ⟨_,j,u⟩ := h
  have add := p.incidence.projective_plus p.moves
  have m := Seed.moves p.incidence p.moves
  obtain ⟨_,sum⟩ := m.sum_exists p.origin j.1 t.1
  obtain ⟨_,total⟩ := m.sum_exists p.origin (.inl rfl) sum.1
  have eq := p.plus_assoc ((add _ _ _).mp u) sum k total
  exact ⟨_,add_second p s j t sum,(add _ _ _).mpr (eq.symm ▸ total)⟩

theorem contact_level (anc : Anchor Q e) (h : Projective.form Q e true x y a) :
    Q x y ↔ a=o := by
  obtain ⟨_,j,u⟩ := h
  have s := (p.incidence.projective_plus p.moves _ _ _).mp u
  refine (pair_hit p j).trans ((anchor_edge p.incidence p.moves anc j.1).trans ?_)
  exact ⟨fun ⟨_,g,k⟩ => (p.incidence.single p.moves s k).trans (p.pin g),
    fun eq => ⟨o,p.origin,eq ▸ s⟩⟩

theorem contact_translation (anc : Anchor Q e) (h : Projective.form Q e true x y a)
    (t : Projective.pairing Q e x v b) (s : IntrinsicSum Q y v w) :
    Q x w ↔ Plus Q e f a b o := by
  have ra : Radial Q e a := by
    obtain ⟨_,_,u⟩ := h
    exact ((p.incidence.projective_plus p.moves _ _ _).mp u).1
  obtain ⟨_,k⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin ra t.1
  refine (contact_level p anc (form_translation p h t s k)).trans ?_
  exact ⟨fun eq => eq ▸ k,p.incidence.single p.moves k⟩

#print axioms add_second
#print axioms form_translation
#print axioms contact_level
#print axioms contact_translation
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
