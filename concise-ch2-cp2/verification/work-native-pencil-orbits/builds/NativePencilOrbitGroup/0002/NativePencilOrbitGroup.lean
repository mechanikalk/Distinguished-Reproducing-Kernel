import NativePencilOrbitGroupCore

/-! Composition realizes associative multiplication. Pulling an intrinsic
sum back through the inverse parallel relation gives left distributivity. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open Seed Direction Generation
open NativeIncidencePlane (Origin Radial Plus Times Inverse)
open PencilMoves (zero_axis product_axis)
variable {X : Type} {Q : X → X → Prop} {e f o x y z a b c d u v w : X}

namespace Spine
variable (p : Spine Q e f o)
include p

theorem associate (xy : Times Q e f x y a) (yz : Times Q e f y z b)
    (xb : Times Q e f x b d) : Times Q e f a z d := by
  obtain ⟨rx,ry⟩ := product_axes xy
  have rz := (product_axes yz).2
  rcases p.split rx with hx|nx
  · obtain rfl := p.pin hx
    obtain rfl := p.incidence.rays.single xy (p.times_zero_left ry)
    obtain rfl := p.incidence.rays.single xb (p.times_zero_left (product_axis yz))
    exact p.times_zero_left rz
  rcases p.split ry with hy|ny
  · obtain rfl := p.pin hy
    obtain rfl := p.incidence.rays.single xy (p.times_zero_right rx)
    obtain rfl := p.incidence.rays.single yz (p.times_zero_left rz)
    obtain rfl := p.incidence.rays.single xb (p.times_zero_right rx)
    exact p.times_zero_left rz
  obtain ⟨_,_,m,hm,mo,mx⟩ := p.scale x rx nx
  obtain rfl := p.pin hm
  obtain ⟨_,_,n,hn,no,ne⟩ := p.scale y ry ny
  obtain rfl := p.pin hn
  have my := p.parallel_at m mo mx xy
  have mb := p.parallel_at m mo mx xb
  exact p.parallel_product (parallel_join n (parallel_reverse m)) ⟨_,no,mo⟩
    ⟨y,ne,my⟩ rz ⟨b,p.parallel_at n no ne yz,mb⟩

theorem mul_assoc (xy : Times Q e f x y a) (yz : Times Q e f y z b)
    (az : Times Q e f a z c) (xb : Times Q e f x b d) : c=d :=
  p.incidence.rays.single az (p.associate xy yz xb)

theorem left_dist (s : Plus Q e f a b c) (xa : Times Q e f x a u)
    (xb : Times Q e f x b v) (xc : Times Q e f x c w) : Plus Q e f u v w := by
  obtain ⟨ra,rb,rc,sum⟩ := (p.incidence.projective_plus p.moves _ _ _).mpr s
  have rx := (product_axes xa).1
  refine (p.incidence.projective_plus p.moves _ _ _).mp
    ⟨product_axis xa,product_axis xb,product_axis xc,?_⟩
  rcases p.split rx with hx|nx
  · obtain rfl := p.pin hx
    obtain rfl := p.incidence.rays.single xa (p.times_zero_left ra)
    obtain rfl := p.incidence.rays.single xb (p.times_zero_left rb)
    obtain rfl := p.incidence.rays.single xc (p.times_zero_left rc)
    obtain ⟨_,t⟩ := p.moves.shifts
    exact ⟨_,t.toProbeSum,(t.zero p.origin _).1⟩
  obtain ⟨_,_,m,hm,mo,mx⟩ := p.scale x rx nx
  obtain rfl := p.pin hm
  have ma := p.parallel_at m mo mx xa
  have mb := p.parallel_at m mo mx xb
  have mc := p.parallel_at m mo mx xc
  exact p.parallel_pull (parallel_reverse m) mo ma mb mc sum

theorem inverse_undo (inv : Inverse Q e f y x) (xz : Times Q e f x z b) :
    Times Q e f y b z := by
  obtain ⟨_,g⟩ := p.product (product_axes inv).1 (product_axis xz)
  exact (p.mul_assoc inv xz (p.unit_left (product_axes xz).2) g).symm ▸ g

theorem inverse_undo_right (inv : Inverse Q e f x y) (zx : Times Q e f z x b) :
    Times Q e f b y z :=
  p.associate zx inv (p.unit_right (product_axes zx).1)
end Spine

structure AxisLaws (Q : X → X → Prop) (e f o : X) : Prop where
  distinct : e≠o
  product : ∀ {x y}, Radial Q e x → Radial Q e y →
    ∃ z, Radial Q e z ∧ Times Q e f x y z ∧ ∀ w, Times Q e f x y w → w=z
  units : ∀ {x}, Radial Q e x → Times Q e f e x x ∧ Times Q e f x e x
  zeros : ∀ {x}, Radial Q e x → Times Q e f o x o ∧ Times Q e f x o o
  nonzero : ∀ {x y z}, ¬ Origin Q x → ¬ Origin Q y → Times Q e f x y z → ¬ Origin Q z
  leftDivision : ∀ {x t}, Radial Q e x → ¬ Origin Q x → Radial Q e t →
    ∃ y, Radial Q e y ∧ Times Q e f x y t ∧ ∀ z, Times Q e f x z t → z=y
  rightDivision : ∀ {x t}, Radial Q e x → ¬ Origin Q x → Radial Q e t →
    ∃ y, Radial Q e y ∧ Times Q e f y x t ∧ ∀ z, Times Q e f z x t → z=y
  inverse : ∀ {x}, Radial Q e x → ¬ Origin Q x →
    ∃ y, Radial Q e y ∧ ¬ Origin Q y ∧ Inverse Q e f x y ∧ Inverse Q e f y x ∧
      ∀ z, Inverse Q e f x z ∨ Inverse Q e f z x → z=y
  associative : ∀ {x y z a b c d}, Times Q e f x y a → Times Q e f y z b →
    Times Q e f a z c → Times Q e f x b d → c=d
  leftDistributive : ∀ {x a b c u v w}, Plus Q e f a b c → Times Q e f x a u →
    Times Q e f x b v → Times Q e f x c w → Plus Q e f u v w

theorem Spine.arithmetic (p : Spine Q e f o) : AxisLaws Q e f o := by
  refine ⟨fun h => p.unit (h.symm ▸ p.origin),?_,fun rx => ⟨p.unit_left rx,p.unit_right rx⟩,
    fun rx => ⟨p.times_zero_left rx,p.times_zero_right rx⟩,p.product_nonzero,
    p.divide_left,p.divide_right,p.two_sided_inverse,p.mul_assoc,p.left_dist⟩
  intro x y rx ry
  obtain ⟨_,xy⟩ := p.product rx ry
  exact ⟨_,product_axis xy,xy,fun _ h => p.incidence.rays.single h xy⟩

#print axioms Spine.associate
#print axioms Spine.mul_assoc
#print axioms Spine.left_dist
#print axioms Spine.inverse_undo
#print axioms Spine.inverse_undo_right
#print axioms AxisLaws
#print axioms Spine.arithmetic
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
