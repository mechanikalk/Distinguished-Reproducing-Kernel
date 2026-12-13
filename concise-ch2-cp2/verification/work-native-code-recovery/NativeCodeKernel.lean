import NativeCodeReversal

/-! In a point-valued compact kernel, the origin is exactly the point
with constant row. Its common output is the first unit. This recovers
incidence from the cubic kernel with no distinguished output labels. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
variable {X Y : Type} {Q : X → X → Prop} {R : Y → Y → Prop}
variable {e f i x y z w o u v : X} {a b c p q l : Y}

open NativeIncidencePlane (Power KernelGraph Bit Both EitherBit)
abbrev Compact (Q : X → X → Prop) (e f : X) := KernelGraph Q e f true

def ConstantRow (K : X → X → X → Prop) (x z : X) := ∀ y, K x y z

def KernelEdges (K : X → X → X → Prop) (x y : X) :=
  ∃ z w, K x y z ∧ ConstantRow K z w

variable (h : Three Q e f i)
include h

theorem compact_value (x y : X) : AxisValue Q e (Compact Q e f x y) := by
  obtain ⟨_,m,r,t,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨b,p⟩ := m.pairing_exists r t x y
  obtain ⟨u,s⟩ := m.sum_exists ho (.inl rfl) (PencilMoves.gram_axis p)
  obtain ⟨z,rz,pow,uniq⟩ := h.drawing_arithmetic.power _ 3 s.1
  refine ⟨z,rz,⟨b,u,p,s,pow⟩,?_⟩
  rintro w ⟨c,v,q,d⟩
  change Plus Q e f e c v ∧ Power Q e f v 3 w at d
  obtain rfl := m.pairing_unique r t p q
  obtain rfl := m.single ho s d.1
  exact uniq _ d.2

theorem compact_unique (a : Compact Q e f x y z) (b : Compact Q e f x y w) : z=w := by
  obtain ⟨_,_,_,one⟩ := compact_value h x y
  exact (one _ a).trans (one _ b).symm

theorem cube_zero (pow : Power Q e f x 3 z) : Origin Q z ↔ Origin Q x := by
  obtain ⟨_,m,r,t,_⟩ := h.ground
  obtain ⟨_,⟨_,⟨_,⟨_,rfl⟩,a⟩,b⟩,c⟩ := pow
  constructor
  · intro hz u hit
    have nz : ¬ Origin Q x := fun hx => hx u hit
    have na := (m.product_nonzero r t a).mpr ⟨m.unit_from_reflection r,nz⟩
    have nb := (m.product_nonzero r t b).mpr ⟨na,nz⟩
    exact (m.product_nonzero r t c).mpr ⟨nb,nz⟩ hz
  · intro hx u hit
    exact (m.factors_nonzero r t c (fun hz => hz u hit)).2 hx

theorem compact_zero (g : Compact Q e f x y z) : Origin Q z ↔ Q x y := by
  obtain ⟨_,m,r,t,_⟩ := h.ground
  obtain ⟨b,a,p,d⟩ := g
  change Plus Q e f e b a ∧ Power Q e f a 3 z at d
  refine (cube_zero h d.2).trans ((Iff.intro (fun ho => ⟨a,ho,d.1⟩) ?_).trans
    (h.edge_pairing p).symm)
  rintro ⟨w,hw,add⟩
  exact m.single hw add d.1 ▸ hw

theorem compact_one (ho : Origin Q o) (p : Pairing Q e f x y o) : Compact Q e f x y e := by
  obtain ⟨_,m,r,_,_⟩ := h.ground
  have one : Radial Q e e := .inl rfl
  have unit := m.times_one r one
  exact ⟨_,_,p,m.plus_zero one ho,e,⟨e,⟨e,⟨one,rfl⟩,unit⟩,unit⟩,unit⟩

theorem pair_zero (ho : Origin Q o) (x : X) : Pairing Q e f x o o := by
  obtain ⟨_,m,_,_,_⟩ := h.ground
  obtain ⟨a,b,g⟩ := m.grid.cover x
  have star := h.real_conj (h.real_zero ho)
  have zero := zero_axis ho (e:=e)
  have mul := fun y (hy : Radial Q e y) => (h.drawing_arithmetic.identities o y ho hy).2.2
  exact ⟨_,_,_,_,_,_,_,_,g,m.on_axis zero ho,star,star,mul a g.1,mul b g.2.1,m.plus_zero zero ho⟩

theorem constant_row : ConstantRow (Compact Q e f) x z ↔ Origin Q x ∧ z=e := by
  constructor
  · intro row
    obtain ⟨_,m,r,_,_⟩ := h.ground
    obtain ⟨o,ho⟩ := r.origin
    have eq := compact_unique h (row o) (compact_one h ho (pair_zero h ho x))
    exact ⟨fun y hit => m.unit_from_reflection r (eq ▸ (compact_zero h (row y)).mpr hit),eq⟩
  · rintro ⟨hx,rfl⟩ y
    exact compact_one h hx (h.hermitian (pair_zero h hx y) (h.real_conj (h.real_zero hx)))

theorem kernel_edges (x y : X) : Q x y ↔ KernelEdges (Compact Q e f) x y := by
  constructor
  · intro hit
    obtain ⟨_,_,g,_⟩ := compact_value h x y
    exact ⟨_,e,g,(constant_row h).mpr ⟨(compact_zero h g).mpr hit,rfl⟩⟩
  · rintro ⟨_,_,g,row⟩
    exact (compact_zero h g).mp ((constant_row h).mp row).1

#print axioms compact_value
#print axioms constant_row
#print axioms kernel_edges
end Concise.NativeIncidenceDiagram.LocalBook.Profile
