import ReturnFrameRegister

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}


/-- The diagonal with coordinates (1,1) cannot be incident to itself. -/
theorem sq_three (p : Spine Q e f o) (anc : Anchor Q e)
    (two : Plus Q e f e e d) (three : Plus Q e f d e t) : ¬ Origin Q t := by
  have re : Radial Q e e := .inl rfl
  obtain ⟨u,g⟩ := p.incidence.make p.moves re re
  have form := evaluate_form p g g (adjoint_unit p) (adjoint_unit p)
    (p.unit_left re) (p.unit_left re) two
  intro z
  exact Polar.clean p anc u (form.mpr ((anchor_edge p.incidence p.moves anc two.1).mpr
    ⟨_,z,(Seed.moves p.incidence p.moves).commute p.origin three⟩))

/-- Factor the Cayley transform without assuming scalar commutation. -/
theorem sq_cayley (p : Spine Q e f o) (ax : Adjoint Q e f x y)
    (xy : Plus Q e f x y o) (ex : Plus Q e f e x a) (ey : Plus Q e f e y b) :
    ∃ c, UnitFactor Q e f c ∧ Times Q e f a c b ∧ Times Q e f c a b := by
  have ops := Seed.moves p.incidence p.moves
  have re : Radial Q e e := .inl rfl
  obtain ⟨d,two⟩ := ops.sum_exists p.origin re re
  have sum := p.plus_medial ex ey two xy (ops.plus_zero two.1 p.origin)
  have nd : ¬ Origin Q d := fun hd => p.not_two ⟨d,hd,two⟩
  have adj := (adjoint_unit p).add p ax ex ey
  have live {a b : X} (s : Plus Q e f a b d) (u : Adjoint Q e f a b) : ¬ Origin Q a := by
    intro hz
    obtain rfl := p.pin hz
    obtain rfl := adjoint_unique p u (adjoint_zero p)
    exact nd ((ops.single p.origin (ops.plus_zero (zero_axis p.origin) p.origin) s) ▸ p.origin)
  have na := live sum adj
  have nb := live (ops.commute p.origin sum) (adj.reverse p)
  have one : CommutesAt Q e f a e := ⟨_,p.unit_right ex.1,p.unit_left ex.1⟩
  obtain ⟨_,aa⟩ := p.product ex.1 ex.1
  have ab := commute_remainder p sum ⟨_,aa,aa⟩ (cayley_sum p two one one)
  obtain ⟨c,_,ac,_⟩ := p.divide_left ex.1 na ey.1
  obtain ⟨ca,unit⟩ := cayley_mate p adj na nb ab ac
  exact ⟨c,unit,ac,ca⟩

/-- The difference between the two squares (1+x)² and (1−x)² is 4x. -/
theorem sq_difference (p : Spine Q e f o)
    (xy : Plus Q e f x y o) (ex : Plus Q e f e x a) (ey : Plus Q e f e y b)
    (aa : Times Q e f a a u) (bb : Times Q e f b b v)
    (two : Plus Q e f e e d) (four : Plus Q e f d d t) (tx : Times Q e f t x w) :
    Plus Q e f v w u := by
  have ops := Seed.moves p.incidence p.moves
  have rx := (product_axes tx).2
  obtain ⟨_,dx⟩ := p.product two.1 rx
  have xx := p.right_dist two (p.unit_left rx) (p.unit_left rx) dx
  obtain ⟨_,dd⟩ := p.product two.1 two.1
  obtain rfl := ops.single p.origin (p.right_dist two (p.unit_left two.1) (p.unit_left two.1) dd) four
  have double := mul_chain p dd dx tx
  have yxx := add_chain p (ops.commute p.origin xy) xx (ops.commute p.origin (ops.plus_zero rx p.origin))
  have ba := ops.commute p.origin (add_chain p (ops.commute p.origin yxx)
    (ops.commute p.origin ey) (ops.commute p.origin ex))
  have ab := p.plus_medial ex ey two xy (ops.plus_zero two.1 p.origin)
  obtain ⟨_,ba'⟩ := p.product ey.1 ex.1
  obtain ⟨_,bd⟩ := p.product ey.1 (product_axis dx)
  obtain ⟨_,da⟩ := p.product (product_axis dx) ex.1
  have first := p.left_dist ba bb bd ba'
  have last := p.right_dist ba ba' da aa
  obtain ⟨_,xx'⟩ := p.product rx rx
  obtain ⟨_,gd,dg⟩ := cayley_sum p xx ⟨_,xx',xx'⟩ ⟨_,xx',xx'⟩
  obtain ⟨_,da',ad⟩ := cayley_sum p ex
    ⟨_,p.unit_right (product_axis dx),p.unit_left (product_axis dx)⟩ ⟨_,dg,gd⟩
  obtain rfl := p.incidence.rays.single da' da
  have split := p.right_dist (ops.commute p.origin ab) bd ad double
  exact add_chain p first split last

/-- Evaluate (x+x⁻¹+2)x as the first square. -/
theorem sq_sum (p : Spine Q e f o) (ex : Plus Q e f e x a)
    (ix : Times Q e f i x e) (xi : Plus Q e f x i h)
    (two : Plus Q e f e e d) (hd : Plus Q e f h d t)
    (aa : Times Q e f a a u) : Times Q e f t x u := by
  have ops := Seed.moves p.incidence p.moves
  have rx := (product_axes ix).2
  obtain ⟨_,dx⟩ := p.product two.1 rx
  obtain ⟨_,hx⟩ := p.product xi.1 rx
  obtain ⟨_,tx⟩ := p.product hd.1 rx
  obtain ⟨_,xx⟩ := p.product rx rx
  obtain ⟨_,ax⟩ := p.product ex.1 rx
  have sum := p.plus_medial (p.right_dist xi xx ix hx)
    (p.right_dist two (p.unit_left rx) (p.unit_left rx) dx)
    (p.right_dist (ops.commute p.origin ex) xx (p.unit_left rx) ax) ex
    (p.left_dist (ops.commute p.origin ex) ax (p.unit_right ex.1) aa)
  exact ops.single p.origin (p.right_dist hd hx dx tx) sum ▸ tx

/-- A Cayley square U=c² suffices to recover x+x⁻¹ by
(1−U)(x+x⁻¹+2)=4. All multiplication order is explicit. -/
theorem sq_decode (p : Spine Q e f o) (rt : Radial Q e t)
    (test : ∀ {c u}, UnitFactor Q e f c → Times Q e f c c u → CommutesAt Q e f t u)
    (ax : Adjoint Q e f x y) (xy : Plus Q e f x y o)
    (nx : ¬ Origin Q x) (ix : Times Q e f i x e)
    (xi : Plus Q e f x i h) : CommutesAt Q e f t h := by
  have ops := Seed.moves p.incidence p.moves
  have re : Radial Q e e := .inl rfl
  obtain ⟨a,ex⟩ := ops.sum_exists p.origin re ax.radial
  obtain ⟨b,ey⟩ := ops.sum_exists p.origin re ax.1
  obtain ⟨d,two⟩ := ops.sum_exists p.origin re re
  obtain ⟨l,four⟩ := ops.sum_exists p.origin two.1 two.1
  obtain ⟨s,hd⟩ := ops.sum_exists p.origin xi.1 two.1
  obtain ⟨c,unit,ac,ca⟩ := sq_cayley p ax xy ex ey
  obtain ⟨u,cc⟩ := p.product unit.radial unit.radial
  obtain ⟨_,aa⟩ := p.product ex.1 ex.1
  obtain ⟨_,bb⟩ := p.product ey.1 ey.1
  obtain ⟨_,lx⟩ := p.product four.1 ax.radial
  have diff := sq_difference p xy ex ey aa bb two four lx
  have sx := sq_sum p ex ix xi two hd aa
  obtain ⟨_,ba⟩ := p.product ey.1 ex.1
  have ab := mul_chain p ac ca ba
  have uaa := p.associate cc (mul_chain p ca aa ba) (mul_chain p ca ab bb)
  obtain ⟨v,uv⟩ := ops.solve p.origin (product_axis cc) re
  have rv := ((p.incidence.projective_plus p.moves _ _ _).mpr uv).2.1
  obtain ⟨_,vs⟩ := p.product rv hd.1
  obtain ⟨_,vx⟩ := p.product (product_axis vs) ax.radial
  have vl := ops.cancel p.origin (p.right_dist uv uaa (mul_chain p vs sx vx)
    (p.unit_left (product_axis aa))) diff
  have prod := p.cancel_right nx (vl ▸ vx) lx
  have live : ¬ Origin Q l := fun z => p.not_two ⟨_,p.double_zero ⟨_,z,four⟩,two⟩
  have nv := (live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr
    (prod ▸ vs : Times Q e f v s l)) live).1
  have one : CommutesAt Q e f t e := ⟨_,p.unit_right rt,p.unit_left rt⟩
  have ct := cayley_sum p two one one
  have cv := commute_remainder p uv (test unit cc) one
  exact commute_remainder p (ops.commute p.origin hd) ct
    (commute_factor p nv (prod ▸ vs : Times Q e f v s l) cv (cayley_sum p four ct ct))

#print axioms sq_three
#print axioms sq_cayley
#print axioms sq_difference
#print axioms sq_sum
#print axioms sq_decode
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
