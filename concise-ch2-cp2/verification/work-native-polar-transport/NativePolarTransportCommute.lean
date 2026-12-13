import NativePolarTransportBase

/-! The two orders of origin-fixing parallel motions agree on the mark
exactly when the product drawn on its axis is commutative. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
open Generation
open NativeIncidencePlane (Times)
variable {X : Type} {Q : X → X → Prop} {e f o : X}

def Abelian (Q : X → X → Prop) (e f : X) :=
  ∀ {x y z}, Times Q e f x y z → Times Q e f y x z

def Central (Q : X → X → Prop) (e o : X) :=
  ∀ M N, Generation.Parallel Q M → Generation.Parallel Q N → M o o → N o o →
    ∀ a b u v, M e a → N e b → M b u → N a v → u=v

theorem abelian_of_planar (d : Planar Q e f) : Abelian Q e f := by
  obtain ⟨_,ho⟩ := d.frame.origin
  exact ((planar_iff.mp d).mobile ho).panel.drawing_comm

theorem central_iff (p : Spine Q e f o) : Central Q e o ↔ Abelian Q e f := by
  constructor
  · intro h x y z xy
    obtain ⟨rx,ry⟩ := product_axes xy
    rcases p.split rx with hx|nx
    · obtain rfl := p.pin hx
      obtain rfl := p.incidence.rays.single xy (p.times_zero_left ry)
      exact p.times_zero_right ry
    rcases p.split ry with hy|ny
    · obtain rfl := p.pin hy
      obtain rfl := p.incidence.rays.single xy (p.times_zero_right rx)
      exact p.times_zero_left rx
    obtain ⟨M,_,m,hm,mo,mx⟩ := p.scale x rx nx
    obtain rfl := p.pin hm
    obtain ⟨N,_,n,hn,no,ny'⟩ := p.scale y ry ny
    obtain rfl := p.pin hn
    obtain ⟨v,nv⟩ := n.total x
    have eq := h M N m n mo no x y z v mx ny' (p.parallel_at m mo mx xy) nv
    exact eq.symm ▸ p.parallel_product n no ny' rx nv
  · intro h M N m n mo no a b u v ma nb mu nv
    have ra := p.parallel_axis m mo (.inl rfl) ma
    have rb := p.parallel_axis n no (.inl rfl) nb
    exact p.incidence.rays.single (h (p.parallel_product m mo ma rb mu))
      (p.parallel_product n no nb ra nv)

#print axioms Abelian
#print axioms Central
#print axioms abelian_of_planar
#print axioms central_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
