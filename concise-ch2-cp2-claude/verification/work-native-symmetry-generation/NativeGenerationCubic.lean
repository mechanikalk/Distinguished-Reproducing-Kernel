import NativeGenerationCubicBend

/-! Dilation covariance and the central difference test for the cube.
Only the final nonzero test requires a restriction on the unit steps. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation
open Seed Direction
open NativeIncidencePlane (Origin Radial Plus Times)
open PencilMoves (product_axis)
variable {X : Type} {Q : X → X → Prop} {e f i x y a b c d u v k j t s w z l : X}
variable {F D G : X → X → Prop}
open Projective (times)

theorem times_square (r : RingLaws Q e)
    (ax : times Q e a x u) (by' : times Q e b y v)
    (ab : times Q e a b c) (xy : times Q e x y d) (uv : times Q e u v z) :
    times Q e c d z := by
  obtain ⟨_,_,xb,_⟩ := r.times _ _ xy.1 by'.1
  obtain ⟨_,_,ub,_⟩ := r.times _ _ uv.1 by'.1
  have mid := (r.times_assoc _ _ _ _ _ _ ax.1 xy.1 by'.1 ax xb).mp ub
  have bx := (r.commutative _ _ _ xy.1 by'.1).2.mp xb
  have cx := (r.times_assoc _ _ _ _ _ _ ax.1 by'.1 xy.1 ab bx).mpr mid
  have out := (r.times_assoc _ _ _ _ _ _ uv.1 by'.1 xy.2.1 ub by').mpr uv
  exact (r.times_assoc _ _ _ _ _ _ cx.1 xy.1 xy.2.1 cx xy).mp out

theorem cube_product (r : RingLaws Q e) (xy : times Q e x y z) (a : Cube Q e x u)
    (b : Cube Q e y v) (c : Cube Q e z w) : times Q e u v w := by
  obtain ⟨_,xx,xu⟩ := a
  obtain ⟨_,yy,yv⟩ := b
  obtain ⟨_,zz,zw⟩ := c
  exact times_square r (times_square r xy xy xx yy zz) xy xu yv zw

theorem cube_axes (g : Cube Q e x a) : Radial Q e x ∧ Radial Q e a := by
  obtain ⟨_,xx,xa⟩ := g
  exact ⟨xx.1,xa.2.2.1⟩

theorem bend_transfer (eq : ∀ x z, F x z ↔ G x z) (g : Bend Q e F x y z) :
    Bend Q e G x y z := by
  obtain ⟨_,_,_,_,_,_,_,add,sub,fa,fb,fc,out,dbl,fin⟩ := g
  exact ⟨_,_,_,_,_,_,_,add,sub,(eq _ _).mp fa,(eq _ _).mp fb,(eq _ _).mp fc,out,dbl,fin⟩

theorem curve_transfer (eq : ∀ x z, F x z ↔ G x z) (g : Curve Q e G) : Curve Q e F := by
  refine ⟨?_,fun a => g.axis ((eq _ _).mp a),(eq _ _).mpr g.unit,?_,?_,?_⟩
  · intro x rx
    obtain ⟨z,k⟩ := g.total x rx
    exact ⟨z,(eq _ _).mpr k⟩
  · intro D d
    obtain ⟨_,h,move⟩ := g.scales D d
    exact ⟨_,h,fun s a b => move s ((eq _ _).mp a) ((eq _ _).mp b)⟩
  · intro y ry
    obtain ⟨_,h,move⟩ := g.linear y ry
    exact ⟨_,h,fun b => move (bend_transfer eq b)⟩
  · obtain ⟨_,b,n⟩ := g.curved
    exact ⟨_,bend_transfer (fun x z => (eq x z).symm) b,n⟩

variable (p : ReciprocalPanel Q e f i)
include p

theorem dilation_times (d : Dilation Q D) (g : D e l) (k : Times Q e f l x z) : D x z := by
  obtain ⟨_,v⟩ := d.total x
  have rx := ((p.times_iff _ _ _).mpr k).2.1
  exact p.incidence.rays.single (p.incidence.product p.movements d g rx v) k ▸ v

theorem bend_exists (rx : Radial Q e x) (ry : Radial Q e y) :
    ∃ z, Bend Q e (Cube Q e) x y z := by
  obtain ⟨_,ho⟩ := p.incidence.origin
  obtain ⟨_,ru,up,_⟩ := p.ring.plus _ _ rx ry
  obtain ⟨_,back⟩ := p.moves.solve ho ry rx
  have down := (p.plus_iff _ _ _).mpr (p.moves.commute ho back)
  obtain ⟨_,ra,a,_⟩ := p.cube_value ru
  obtain ⟨_,rb,b,_⟩ := p.cube_value down.1
  obtain ⟨_,rc,c,_⟩ := p.cube_value rx
  obtain ⟨_,rw,out,_⟩ := p.ring.plus _ _ ra rb
  obtain ⟨_,rd,dbl,_⟩ := p.ring.plus _ _ rc rc
  obtain ⟨_,last⟩ := p.moves.solve ho rd rw
  exact ⟨_,_,_,_,_,_,_,_,up,down,a,b,c,out,dbl,(p.plus_iff _ _ _).mpr last⟩

theorem cube_bend_iff (slope : CubeSlope Q e f y l) :
    Bend Q e (Cube Q e) x y z ↔ Times Q e f l x z := by
  refine ⟨cube_bend p slope,fun prod => ?_⟩
  have ry : Radial Q e y := by
    obtain ⟨_,_,_,sq,_⟩ := slope
    exact ((p.times_iff _ _ _).mpr sq).1
  obtain ⟨_,g⟩ := bend_exists p ((p.times_iff _ _ _).mpr prod).2.1 ry
  exact p.incidence.rays.single (cube_bend p slope g) prod ▸ g

theorem cube_curve_iff (slope : CubeSlope Q e f e l) : Curve Q e (Cube Q e) ↔ ¬ Origin Q l := by
  have rl : Radial Q e l := by
    obtain ⟨_,_,_,_,_,_,last⟩ := slope
    exact last.1
  have bend := cube_bend_iff p (x:=e) (z:=l) slope
  constructor
  · intro g
    obtain ⟨_,b,n⟩ := g.curved
    exact p.incidence.rays.single (cube_bend p slope b) (p.moves.times_one p.reflection rl) ▸ n
  · intro n
    have one := (p.times_iff _ _ _).mpr (p.moves.one_times (x:=e) (.inl rfl))
    refine ⟨?_,fun k => cube_axes k,⟨_,one,one⟩,?_,?_,
      ⟨l,bend.mpr (p.moves.times_one p.reflection rl),n⟩⟩
    · intro x rx
      obtain ⟨_,_,g,_⟩ := p.cube_value rx
      exact ⟨_,g⟩
    · intro D d
      obtain ⟨_,da⟩ := d.total e
      obtain ⟨_,rc,c,_⟩ := p.cube_value (d.ray da)
      obtain ⟨_,g,gc⟩ := p.movements.dilations _ rc
      refine ⟨_,g,?_⟩
      intro x y a b h k j
      have mul := p.incidence.product p.movements d da (cube_axes k).1 h
      exact dilation_times p g gc ((p.times_iff _ _ _).mp
        (cube_product p.ring ((p.times_iff _ _ _).mpr mul) c k j))
    · intro y ry
      obtain ⟨_,s⟩ := cube_slope p ry
      have rad := s
      obtain ⟨_,_,_,_,_,_,last⟩ := rad
      obtain ⟨_,d,dl⟩ := p.movements.dilations _ last.1
      exact ⟨_,d,fun g => dilation_times p d dl (cube_bend p s g)⟩

theorem cube_curve_fresh (fresh : NoReturn Q e) : Curve Q e (Cube Q e) := by
  obtain ⟨hb,m,r,t⟩ := p.toPanel
  obtain ⟨_,ho⟩ := r.origin
  have re : Radial Q e e := .inl rfl
  obtain ⟨_,two⟩ := m.sum_exists ho re re
  obtain ⟨_,three⟩ := m.sum_exists ho two.1 re
  obtain ⟨_,six⟩ := m.product_exists r t two.1 three.1
  have dbl := m.right_dist r t hb two (m.one_times three.1) (m.one_times three.1) six
  have inc := (p.plus_iff _ _ _).mpr two
  exact (cube_curve_iff p ⟨_,_,_,m.one_times re,two,m.commute ho three,dbl⟩).mpr
    ((m.product_nonzero r t six).mpr ⟨fresh p.mark_unit inc,
      fresh (p.mark_unit.step inc) ((p.plus_iff _ _ _).mpr three)⟩)

omit p in
theorem cube_curve (m : Mobile Q e f i) : Curve Q e (Cube Q e) :=
  cube_curve_fresh m.panel (m.panel.no_return m.bootstrap.clean)

omit p in
theorem curve_of_cube (m : Mobile Q e f i) (eq : ∀ x z, F x z ↔ Cube Q e x z) :
    Curve Q e F := curve_transfer eq (cube_curve m)

#print axioms times_square
#print axioms cube_product
#print axioms cube_axes
#print axioms bend_transfer
#print axioms curve_transfer
#print axioms dilation_times
#print axioms bend_exists
#print axioms cube_bend_iff
#print axioms cube_curve_iff
#print axioms cube_curve_fresh
#print axioms cube_curve
#print axioms curve_of_cube
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation
