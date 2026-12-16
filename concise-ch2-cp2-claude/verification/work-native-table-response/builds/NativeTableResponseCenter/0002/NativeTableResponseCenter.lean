import NativeTableResponseMiddle

/-! Write a = xk, b = kx and b + c = a. Since c commutes with x and k it commutes with a. The same test on a and k makes ck commute with a. Thus c(ka) = c(ak), so if c and k are nonzero cancellation yields a = b. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
open Seed Direction Generation
open NativeIncidencePlane (Origin Radial Grid Same Corner Plus Times Opposite Conjugate AddPoint)
open PencilMoves (zero_axis product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o x y z w a b c d r s u v l t j k : X}

theorem difference_comm (p : Spine Q e f o) (g : ∀ {x k a b c},
    Times Q e f x k a → Times Q e f k x b → Plus Q e f b c a →
    (∀ {d}, Times Q e f c x d → Times Q e f x c d) ∧
      (∀ {d}, Times Q e f c k d → Times Q e f k c d)) : Abelian Q e f := by
  intro x k a xk
  have m := Seed.moves p.incidence p.moves
  obtain ⟨rx,rk⟩ := product_axes xk
  rcases p.split rk with hk|nk
  · obtain rfl := p.pin hk
    obtain rfl := p.incidence.rays.single xk (p.times_zero_right rx)
    exact p.times_zero_left rx
  obtain ⟨b,kx⟩ := p.product rk rx
  have ra := product_axis xk
  have rb := product_axis kx
  obtain ⟨c,diff⟩ := m.solve p.origin rb ra
  have rc := ((p.incidence.projective_plus p.moves _ _ _).mpr diff).2.1
  rcases p.split rc with hc|nc
  · obtain rfl := p.pin hc
    exact (m.single p.origin (m.plus_zero rb p.origin) diff) ▸ kx
  obtain ⟨_,ck⟩ := p.product rc rk
  obtain ⟨_,cx⟩ := p.product rc rx
  obtain ⟨_,ca⟩ := p.product rc ra
  obtain ⟨_,xck⟩ := p.product rx (product_axis ck)
  obtain ⟨xc,kc⟩ := g xk kx diff
  obtain rfl := p.mul_assoc (xc cx) ck (p.associate cx xk ca) xck
  have ac := p.associate xk (kc ck) xck
  obtain ⟨_,ak⟩ := p.product ra rk
  obtain ⟨_,ka⟩ := p.product rk ra
  have bk := p.associate kx xk ka
  have diff' := p.right_dist diff bk ck ak
  obtain ⟨_,cka⟩ := p.product rc (product_axis ka)
  have ad := (g ak ka diff').1 (p.associate ck ka cka)
  have cak := p.associate ac ck ad
  obtain ⟨_,cak'⟩ := p.product rc (product_axis ak)
  have eq := p.mul_assoc ca ak cak cak'
  have eq' := PencilMoves.cancel_factor p.incidence.rays nc (eq ▸ cka) cak'
  exact (p.cancel_right nk bk (eq'.symm ▸ ak)) ▸ kx

theorem mixed_comm (p : Spine Q e f o) (g : Mixed Q e f) : Abelian Q e f :=
  difference_comm p (commute_difference p g)

theorem mixed_iff (p : Spine Q e f o) : Mixed Q e f ↔ Abelian Q e f :=
  ⟨mixed_comm p,fun abelian {_ _ _ _ _} _ _ prod => abelian prod⟩

#print axioms difference_comm
#print axioms mixed_comm
#print axioms mixed_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
