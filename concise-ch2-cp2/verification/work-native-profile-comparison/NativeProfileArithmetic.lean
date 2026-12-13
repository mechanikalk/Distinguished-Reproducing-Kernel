import NativeLookupSolution

/-! Recover both scalar operations from the one graph (x,y) ↦ xy+x.
Taking x equal to the unit gives the successor graph. Precomposing
in the second argument with a predecessor gives multiplication.
Division by a nonzero first summand then recovers addition. -/
set_option genInjectivity false
set_option maxHeartbeats 1800000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Plus Times)
variable {X Y : Type}

def StepProduct (Q : X → X → Prop) (e f x y z : X) :=
  ∃ u, Times Q e f x y u ∧ Plus Q e f u x z

structure ScalarMap (Q : X → X → Prop) (e f : X)
    (R : Y → Y → Prop) (a b : Y) (G : X → Y → Prop) : Prop where
  unit : G e a
  total : ∀ x, Radial Q e x → ∃ y, G x y
  axes : ∀ {x y}, G x y → Radial Q e x ∧ Radial R a y
  origin : ∀ {x y}, G x y → (Origin Q x ↔ Origin R y)
  step : ∀ {x y z p q r}, G x p → G y q → G z r →
    StepProduct Q e f x y z → StepProduct R a b p q r

variable {Q : X → X → Prop} {e f i : X} {R : Y → Y → Prop} {a b c : Y} {G : X → Y → Prop}

theorem step_unit (h : Three Q e f i) {x z : X} (hx : Radial Q e x) :
    StepProduct Q e f e x z ↔ Plus Q e f x e z := by
  obtain ⟨_,m,s,t,_⟩ := h.ground
  have one := m.one_times hx
  exact ⟨fun ⟨_,mul,add⟩ => (m.full_rays s t).single mul one ▸ add,
    fun add => ⟨x,one,add⟩⟩

theorem step_shift (h : Three Q e f i) {x y u z : X} (hx : Radial Q e x)
    (hu : Radial Q e u) (add : Plus Q e f u e y) :
    StepProduct Q e f x u z ↔ Times Q e f x y z := by
  obtain ⟨_,m,s,t,_⟩ := h.ground
  constructor
  · rintro ⟨_,mul,hs⟩
    obtain ⟨_,ho⟩ := s.origin
    obtain ⟨_,prod⟩ := m.product_exists s t hx add.1
    exact m.single ho (m.left_dist s t h.no_box add mul (m.times_one s hx) prod) hs ▸ prod
  · intro prod
    obtain ⟨_,mul⟩ := m.product_exists s t hx hu
    exact ⟨_,mul,m.left_dist s t h.no_box add mul (m.times_one s hx) prod⟩

namespace ScalarMap
variable (d : ScalarMap Q e f R a b G) (h : Three Q e f i) (k : Three R a b c)
include d h k

/-- The equation x·0+x=x forces uniqueness of the output of G. -/
theorem single {x : X} {y z : Y} (gy : G x y) (gz : G x z) : y=z := by
  obtain ⟨_,m,s,_,_⟩ := h.ground
  obtain ⟨_,n,v,w,_⟩ := k.ground
  obtain ⟨o,ho⟩ := s.origin
  obtain ⟨j,gj⟩ := d.total o (PencilMoves.zero_axis ho)
  have hj := (d.origin gj).mp ho
  obtain ⟨xr,yr⟩ := d.axes gy
  have xo : Times Q e f x o o := ⟨x,e,m.on_axis xr ho,m.on_axis (.inl rfl) ho,xr⟩
  have yj : Times R a b y j j := ⟨y,a,n.on_axis yr hj,n.on_axis (.inl rfl) hj,yr⟩
  obtain ⟨_,mul,add⟩ := d.step gy gj gz ⟨o,xo,m.commute ho (m.plus_zero xr ho)⟩
  have eq := (n.full_rays v w).single mul yj
  exact n.single hj (n.commute hj (n.plus_zero yr hj)) (eq ▸ add)

theorem successor {x y : X} {p q : Y} (gx : G x p) (gy : G y q)
    (s : Plus Q e f x e y) : Plus R a b p a q :=
  (step_unit k (d.axes gx).2).mp
    (d.step d.unit gx gy ((step_unit h (d.axes gx).1).mpr s))

theorem times {x y z : X} {p q r : Y} (gx : G x p) (gy : G y q) (gz : G z r)
    (t : Times Q e f x y z) : Times R a b p q r := by
  obtain ⟨_,m,s,_,_⟩ := h.ground
  obtain ⟨_,ho⟩ := s.origin
  obtain ⟨u,eu⟩ := m.solve ho (.inl rfl) (d.axes gy).1
  have ur := ((m.vertical ho).mpr eu).axes.2.1
  obtain ⟨_,gu⟩ := d.total u ur
  have ue := m.commute ho eu
  have input := (step_shift h (d.axes gx).1 ur ue).mpr t
  exact (step_shift k (d.axes gx).2 (d.axes gu).2 (d.successor h k gu gy ue)).mp
    (d.step gx gu gz input)

theorem plus {x y z : X} {p q r : Y} (gx : G x p) (gy : G y q) (gz : G z r)
    (t : Plus Q e f x y z) : Plus R a b p q r := by
  obtain ⟨_,m,s,u,_⟩ := h.ground
  obtain ⟨_,n,v,w,_⟩ := k.ground
  obtain ⟨_,ho⟩ := s.origin
  obtain ⟨_,hj⟩ := v.origin
  rcases m.origin_split s (d.axes gx).1 with ox|hx
  · have yz := m.single ho (m.commute ho (m.plus_zero (d.axes gy).1 ox)) t
    have qr := d.single h k (yz ▸ gy) gz
    exact qr ▸ n.commute hj (n.plus_zero (d.axes gy).2 ((d.origin gx).mp ox))
  obtain ⟨l,hl,prod,_⟩ := m.divide u (d.axes gx).1 hx (d.axes gy).1
  obtain ⟨_,gl⟩ := d.total l hl
  obtain ⟨_,mul,add⟩ := d.step gx gl gz ⟨y,prod,m.commute ho t⟩
  have eq := (n.full_rays v w).single mul (d.times h k gx gl gy prod)
  exact n.commute hj (eq ▸ add)

#print axioms StepProduct
#print axioms ScalarMap
#print axioms step_unit
#print axioms step_shift
#print axioms single
#print axioms successor
#print axioms times
#print axioms plus
end ScalarMap
end Concise.NativeIncidenceDiagram.LocalBook.Profile
