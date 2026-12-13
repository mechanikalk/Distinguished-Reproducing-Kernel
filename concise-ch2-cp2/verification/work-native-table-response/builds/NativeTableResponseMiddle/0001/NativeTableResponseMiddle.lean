import NativeTableResponseBase

/-! If xy and yx commute, then their difference commutes with yx.
Replacing one factor by its sum with the unit keeps the difference
and shifts yx by the other factor. Cancel the common summand. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
open NativeIncidencePlane (Plus Times)
open PencilMoves (product_axis)
variable {X : Type} {Q : X → X → Prop} {e f o x y a b c d u v w : X}

def Mixed (Q : X → X → Prop) (e f : X) :=
  ∀ {x k a b z}, Times Q e f x k a → Times Q e f k x b →
    Times Q e f a b z → Times Q e f b a z

variable (p : Spine Q e f o) (g : Mixed Q e f)
include p g

theorem mixed_sub (xy : Times Q e f x y a) (yx : Times Q e f y x b)
    (diff : Plus Q e f b c a) (cb : Times Q e f c b d) : Times Q e f b c d := by
  have rb := product_axis yx
  obtain ⟨_,bb⟩ := p.product rb rb
  obtain ⟨_,ab⟩ := p.product (product_axis xy) rb
  obtain ⟨_,bc⟩ := p.product rb (product_axes cb).1
  have eq := (Seed.moves p.incidence p.moves).cancel p.origin
    (p.left_dist diff bb bc (g xy yx ab)) (p.right_dist diff bb cb ab)
  exact eq ▸ bc

theorem mixed_shift (xy : Times Q e f x y a) (yx : Times Q e f y x b)
    (diff : Plus Q e f b c a) (av : Plus Q e f a v u) (bv : Plus Q e f b v w)
    {l r : X} (lr : Times Q e f l r u) (rl : Times Q e f r l w)
    (cv : Times Q e f c v d) : Times Q e f v c d := by
  have m := Seed.moves p.incidence p.moves
  obtain ⟨rc,rv⟩ := product_axes cv
  have shift := p.plus_medial bv (m.plus_zero rc p.origin) diff (m.plus_zero rv p.origin) av
  obtain ⟨_,cb⟩ := p.product rc (product_axis yx)
  obtain ⟨_,cw⟩ := p.product rc bv.1
  obtain ⟨_,vc⟩ := p.product rv rc
  have eq := m.cancel p.origin
    (p.right_dist bv (mixed_sub p g xy yx diff cb) vc (mixed_sub p g lr rl shift cw))
    (p.left_dist bv cb cv cw)
  exact eq ▸ vc

theorem commute_difference (xy : Times Q e f x y a) (yx : Times Q e f y x b)
    (diff : Plus Q e f b c a) :
    (∀ {d}, Times Q e f c x d → Times Q e f x c d) ∧
    (∀ {d}, Times Q e f c y d → Times Q e f y c d) := by
  have m := Seed.moves p.incidence p.moves
  obtain ⟨rx,ry⟩ := product_axes xy
  constructor
  · obtain ⟨_,s⟩ := m.sum_exists p.origin ry (.inl rfl)
    obtain ⟨_,lr⟩ := p.product rx s.1
    obtain ⟨_,rl⟩ := p.product s.1 rx
    exact fun h => mixed_shift p g xy yx diff (p.left_dist s xy (p.unit_right rx) lr)
      (p.right_dist s yx (p.unit_left rx) rl) lr rl h
  · obtain ⟨_,s⟩ := m.sum_exists p.origin rx (.inl rfl)
    obtain ⟨_,lr⟩ := p.product s.1 ry
    obtain ⟨_,rl⟩ := p.product ry s.1
    exact fun h => mixed_shift p g xy yx diff (p.right_dist s xy (p.unit_left ry) lr)
      (p.left_dist s yx (p.unit_right ry) rl) lr rl h

#print axioms Mixed
#print axioms mixed_sub
#print axioms mixed_shift
#print axioms commute_difference
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
