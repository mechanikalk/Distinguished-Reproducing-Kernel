import ReturnGeneratedRationalNumbers


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}


variable {L : X → X → X → Prop}
variable {s n g : X}


variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}


open Concise.FieldModel

open NativeIncidencePlane (Numeral)
open PencilMoves (cancel_factor)

variable {α β γ : Nat} {u₀ v₀ : Rational.Diff} {r₀ s₀ : Rational.Raw}

theorem ge_rat_num_neg (p : Spine Q e f o) (hx : ge_rat_num Q e f u₀ x)
    (neg : Plus Q e f y x o) : ge_rat_num Q e f (-u₀) y := by
  obtain ⟨a,b,ha,hb,bx⟩ := hx
  have m := Seed.moves p.incidence p.moves
  have ob := m.commute p.origin (m.plus_zero (numeral_radial hb) p.origin)
  exact ⟨b,a,hb,ha,m.commute p.origin (add_chain p neg (m.commute p.origin bx) ob)⟩

/-- Multiply a signed numerator by c-d by subtracting the two scaled
    numerators. This also covers zero and negative factors. -/
theorem ge_rat_num_product (p : Spine Q e f o) (hx : ge_rat_num Q e f u₀ x)
    (hy : ge_rat_num Q e f v₀ y) (h : Times Q e f x y z) :
    ge_rat_num Q e f (u₀*v₀) z := by
  obtain ⟨c,d,hc,hd,dy⟩ := hy
  have m := Seed.moves p.incidence p.moves
  have rx := (product_axes h).1
  obtain ⟨_,xc⟩ := p.product rx (numeral_radial hc)
  obtain ⟨_,xd⟩ := p.product rx (numeral_radial hd)
  obtain ⟨_,neg⟩ := m.solve p.origin (product_axis xd) (zero_axis p.origin)
  have inv := m.commute p.origin neg
  have oz := m.commute p.origin (m.plus_zero (product_axis h) p.origin)
  have total := add_chain p inv (p.left_dist dy xd h xc) oz
  have eq : u₀*v₀ = u₀.scale v₀.a + -(u₀.scale v₀.b) :=
    Rational.Diff.ext rfl (Nat.add_comm _ _)
  rw [eq]
  exact ge_rat_num_sum p (ge_rat_num_scale p hx hc xc)
    (ge_rat_num_neg p (ge_rat_num_scale p hx hd xd) inv) (m.commute p.origin total)

/-- Read a raw fraction by requiring d*x to realize the signed numerator. -/
def ge_rat_raw (Q : X → X → Prop) (e f : X) (r₀ : Rational.Raw) (x : X) : Prop :=
  ∃ d n, Numeral Q e f r₀.den d ∧ ge_rat_num Q e f r₀.num n ∧ Times Q e f d x n

theorem ge_rat_raw_total (s : Start Q e f o) (r₀ : Rational.Raw) :
    ∃ x, ge_rat_raw Q e f r₀ x := by
  have p := s.1.spine
  obtain ⟨d,hd,md,_⟩ := Temperature.index_value p r₀.den
  obtain ⟨n,hn⟩ := ge_rat_num_total p r₀.num
  have nz := (Temperature.index_positive p s.from_contact hd r₀.pos).2
  obtain ⟨x,_,dx,_⟩ := p.divide_left md.radial nz (ge_rat_num_axis p hn)
  exact ⟨x,d,n,hd,hn,dx⟩

theorem ge_rat_raw_axis (hx : ge_rat_raw Q e f r₀ x) : Radial Q e x := by
  obtain ⟨_,_,_,_,dx⟩ := hx
  exact (product_axes dx).2

/-- Both fractions can be read against the same denominator. -/
theorem ge_rat_raw_joint (p : Spine Q e f o) (ab : Abelian Q e f)
    (hx : ge_rat_raw Q e f r₀ x) (hy : ge_rat_raw Q e f s₀ y) :
    ∃ k u v, Numeral Q e f (r₀.den*s₀.den) k ∧
      ge_rat_num Q e f (r₀.num.scale s₀.den) u ∧
      ge_rat_num Q e f (s₀.num.scale r₀.den) v ∧
      Times Q e f k x u ∧ Times Q e f k y v := by
  obtain ⟨d,n,hd,hn,dx⟩ := hx
  obtain ⟨c,m,hc,hm,cy⟩ := hy
  obtain ⟨k,hk,dc⟩ := ge_rat_num_mul p hd hc
  obtain ⟨u,nc⟩ := p.product (product_axis dx) (numeral_radial hc)
  obtain ⟨v,md⟩ := p.product (product_axis cy) (numeral_radial hd)
  exact ⟨k,u,v,hk,ge_rat_num_scale p hn hc nc,ge_rat_num_scale p hm hd md,
    p.associate (ab dc) dx (ab nc),p.associate dc cy (ab md)⟩

theorem ge_rat_raw_equal (s : Start Q e f o)
    (hx : ge_rat_raw Q e f r₀ x) (hy : ge_rat_raw Q e f s₀ y)
    (eq : Rational.Raw.eqv r₀ s₀) : x=y := by
  have p := s.1.spine
  obtain ⟨_,_,_,hk,hu,hv,kx,ky⟩ :=
    ge_rat_raw_joint p ((commute_abelian p).mp s.2.1) hx hy
  have nz := (Temperature.index_positive p s.from_contact hk (Nat.mul_pos r₀.pos s₀.pos)).2
  obtain rfl := ge_rat_num_equal p hu hv eq
  exact cancel_factor p.incidence.rays nz kx ky

theorem ge_rat_raw_sum (p : Spine Q e f o) (ab : Abelian Q e f)
    (hx : ge_rat_raw Q e f r₀ x) (hy : ge_rat_raw Q e f s₀ y) (h : Plus Q e f x y z) :
    ge_rat_raw Q e f (Rational.Raw.plus r₀ s₀) z := by
  obtain ⟨k,_,_,hk,hu,hv,kx,ky⟩ := ge_rat_raw_joint p ab hx hy
  obtain ⟨_,kz⟩ := p.product (numeral_radial hk) h.1
  exact ⟨k,_,hk,ge_rat_num_sum p hu hv (p.left_dist h kx ky kz),kz⟩

theorem ge_rat_raw_product (p : Spine Q e f o) (ab : Abelian Q e f)
    (hx : ge_rat_raw Q e f r₀ x) (hy : ge_rat_raw Q e f s₀ y) (h : Times Q e f x y z) :
    ge_rat_raw Q e f (Rational.Raw.times r₀ s₀) z := by
  obtain ⟨d,n,hd,hn,dx⟩ := hx
  obtain ⟨c,m,hc,hm,cy⟩ := hy
  obtain ⟨k,hk,dc⟩ := ge_rat_num_mul p hd hc
  obtain ⟨_,nm⟩ := p.product (product_axis dx) (product_axis cy)
  obtain ⟨_,mx⟩ := p.product (product_axis cy) (product_axes h).1
  exact ⟨k,_,hk,ge_rat_num_product p hn hm nm,
    p.associate dc (mul_chain p cy (ab h) mx) (mul_chain p dx (ab mx) nm)⟩

#print axioms ge_rat_num_neg
#print axioms ge_rat_num_product
#print axioms ge_rat_raw
#print axioms ge_rat_raw_total
#print axioms ge_rat_raw_axis
#print axioms ge_rat_raw_joint
#print axioms ge_rat_raw_equal
#print axioms ge_rat_raw_sum
#print axioms ge_rat_raw_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
