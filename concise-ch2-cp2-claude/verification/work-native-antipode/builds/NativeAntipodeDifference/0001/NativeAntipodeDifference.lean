import NativeContactDual

/-! Two expressions on a single measurement ray. Their order can be interchanged using the sum of the two factors alone. -/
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

variable {d h : X}
variable (p : Spine Q e f o)
include p

theorem add_chain (ab : Plus Q e f a b u) (bc : Plus Q e f b c v)
    (uc : Plus Q e f u c x) : Plus Q e f a v x := by
  obtain ⟨_,s⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin
    ((p.incidence.projective_plus p.moves _ _ _).mpr ab).1 bc.1
  exact (p.plus_assoc ab bc uc s).symm ▸ s

theorem mul_chain (ab : Times Q e f a b u) (bc : Times Q e f b c v)
    (uc : Times Q e f u c x) : Times Q e f a v x := by
  obtain ⟨_,s⟩ := p.product (product_axes ab).1 (product_axis bc)
  exact (p.mul_assoc ab bc uc s).symm ▸ s

theorem opposite_squares (hn : Plus Q e f h n e) (en : Plus Q e f e n d)
    (nn : Plus Q e f n n b) (bb : Plus Q e f b b c)
    (hh : Times Q e f h h u) (dd : Times Q e f d d v) :
    Plus Q e f u c v ∧ ∀ z, Times Q e f d h z → Times Q e f h d z := by
  have m := Seed.moves p.incidence p.moves
  have rh := (product_axes hh).1
  have rd := en.1
  obtain ⟨_,two⟩ := m.sum_exists p.origin (a:=e) (b:=e) (.inl rfl) (.inl rfl)
  have hd := add_chain p hn (m.commute p.origin en) two
  have hb := add_chain p hn nn en
  obtain ⟨_,x⟩ := p.product rh rd
  obtain ⟨_,y⟩ := p.product rd rh
  obtain ⟨_,a₂⟩ := p.product rd two.1
  obtain ⟨_,b₂⟩ := p.product two.1 rd
  have eq := p.incidence.single p.moves (p.left_dist two (p.unit_right rd) (p.unit_right rd) a₂)
    (p.right_dist two (p.unit_left rd) (p.unit_left rd) b₂)
  have same := m.cancel p.origin (p.left_dist (m.commute p.origin hd) dd y a₂)
    (p.right_dist (m.commute p.origin hd) dd x (eq.symm ▸ b₂))
  obtain rfl := same
  obtain ⟨_,bh⟩ := p.product nn.1 rh
  obtain ⟨_,bd⟩ := p.product nn.1 rd
  obtain ⟨_,tb⟩ := p.product nn.1 two.1
  have total := p.incidence.single p.moves (p.left_dist two (p.unit_right nn.1) (p.unit_right nn.1) tb) bb
  have add := p.left_dist hd bh bd (total ▸ tb)
  exact ⟨add_chain p (p.right_dist hb hh bh y) add (p.right_dist hb x bd dd),
    fun _ w => p.incidence.rays.single y w ▸ x⟩

#print axioms add_chain
#print axioms mul_chain
#print axioms opposite_squares
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
