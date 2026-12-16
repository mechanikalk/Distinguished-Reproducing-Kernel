import NativeTableResponseBase

/-! Compare h t h and h h h without commuting any factors.
At a vanishing h, the identity h x = x t replaces cancellation of h. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
open NativeIncidencePlane (Plus Times)
open PencilMoves (cancel_factor)
variable {X : Type} {Q : X → X → Prop} {e f o x y a b h t u v w : X}

theorem sandwich_cancel (p : Spine Q e f o) (xy : Times Q e f x y a)
    (yx : Times Q e f y x b) (ea : Plus Q e f e a h) (eb : Plus Q e f e b t)
    (ht : Times Q e f h t u) (uh : Times Q e f u h w) (hh : Times Q e f h h v)
    (vh : Times Q e f v h w) : a=b := by
  have m := Seed.moves p.incidence p.moves
  suffices eq : h=t from m.cancel p.origin (eq ▸ ea) eb
  rcases p.split ea.1 with zero|nh
  · have rx := (product_axes xy).1
    have nx : ¬ NativeIncidencePlane.Origin Q x := by
      intro hx
      obtain rfl := p.pin hx
      obtain rfl := p.incidence.rays.single xy (p.times_zero_left (product_axes xy).2)
      exact p.unit (m.single p.origin ea (m.plus_zero (.inl rfl) p.origin) ▸ zero)
    obtain ⟨_,xb⟩ := p.product rx (PencilMoves.product_axis yx)
    obtain ⟨_,xt⟩ := p.product rx eb.1
    have ax := p.associate xy yx xb
    have hx : Times Q e f h x o := (p.pin zero).symm ▸ p.times_zero_left rx
    have eq := m.single p.origin (p.right_dist ea (p.unit_left rx) ax hx)
      (p.left_dist eb (p.unit_right rx) xb xt)
    exact cancel_factor p.incidence.rays nx
      ((p.pin zero).symm ▸ p.times_zero_right rx : Times Q e f x h o) (eq.symm ▸ xt)
  · exact cancel_factor p.incidence.rays nh hh (p.cancel_right nh uh vh ▸ ht)

#print axioms sandwich_cancel
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
