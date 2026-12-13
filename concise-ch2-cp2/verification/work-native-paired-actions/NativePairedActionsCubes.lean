import NativeTableResponseDual

/-! The difference of consecutive cubes is one plus three times
the product of the consecutive points. A second difference then
recovers the point itself by cancelling nonzero central factors. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
open Seed Generation
open NativeIncidencePlane (Origin Radial Plus Times)
open PencilMoves (product_axis)
variable {X : Type} {Q : X → X → Prop} {e f o x y z d r : X}

def InCenter (Q : X → X → Prop) (e f x : X) :=
  ∀ {y z}, Times Q e f x y z → Times Q e f y x z

variable (p : Spine Q e f o)
include p

theorem center_add (s : Plus Q e f x y z) (cx : InCenter Q e f x) (cy : InCenter Q e f y) :
    InCenter Q e f z := by
  intro b c zb
  obtain ⟨rx,ry,_,_⟩ := (p.incidence.projective_plus p.moves _ _ _).mpr s
  have rb := (product_axes zb).2
  obtain ⟨_,xb⟩ := p.product rx rb
  obtain ⟨_,yb⟩ := p.product ry rb
  obtain ⟨_,bz⟩ := p.product rb s.1
  exact p.incidence.single p.moves (p.left_dist s (cx xb) (cy yb) bz)
    (p.right_dist s xb yb zb) ▸ bz

theorem center_sub (s : Plus Q e f x y z) (cx : InCenter Q e f x) (cz : InCenter Q e f z) :
    InCenter Q e f y := by
  intro b c yb
  obtain ⟨ry,rb⟩ := product_axes yb
  obtain ⟨_,xb⟩ := p.product ((p.incidence.projective_plus p.moves _ _ _).mpr s).1 rb
  obtain ⟨_,zb⟩ := p.product s.1 rb
  obtain ⟨_,by'⟩ := p.product rb ry
  exact (Seed.moves p.incidence p.moves).cancel p.origin
    (p.left_dist s (cx xb) by' (cz zb)) (p.right_dist s xb yb zb) ▸ by'

theorem center_cancel (m : Times Q e f x y z) (nx : ¬ Origin Q x)
    (cx : InCenter Q e f x) (cz : InCenter Q e f z) : InCenter Q e f y := by
  intro b c yb
  have rb := (product_axes yb).2
  obtain ⟨_,xb⟩ := p.product (product_axes m).1 rb
  obtain ⟨_,zb⟩ := p.product (product_axis m) rb
  obtain ⟨_,by',yb'⟩ := commutes_cancel p ⟨_,cx xb,xb⟩ nx (cx m) ⟨_,cz zb,zb⟩
  exact p.incidence.rays.single yb' yb ▸ by'

variable (a : Anchor Q e)
  (h : ∀ {x b c y z}, Times Q e f x x b → Times Q e f b x c →
      Times Q e f c y z → Times Q e f y c z)
include a h

theorem center_successive (s : Plus Q e f x e d) (xd : Times Q e f x d r) :
    InCenter Q e f r := by
  have m := Seed.moves p.incidence p.moves
  have one := depth_unit p
  have rx := (product_axes xd).1
  have rr := product_axis xd
  obtain ⟨_,xx⟩ := p.product rx rx
  obtain ⟨_,cube⟩ := p.product (product_axis xx) rx
  obtain ⟨_,dd⟩ := p.product s.1 s.1
  obtain ⟨_,nextCube⟩ := p.product (product_axis dd) s.1
  obtain ⟨_,rX⟩ := p.product rr rx
  obtain ⟨_,rD⟩ := p.product rr s.1
  have square := p.left_dist s xx (p.unit_right rx) xd
  have nextSquare := p.right_dist s xd (p.unit_left s.1) dd
  have first := p.right_dist square cube xx rX
  have second := p.left_dist s rX (p.unit_right rr) rD
  have total := p.right_dist nextSquare rD dd nextCube
  obtain ⟨_,up⟩ := m.sum_exists p.origin (product_axis cube) one.radial
  obtain ⟨_,mid⟩ := m.sum_exists p.origin first.1 s.1
  have regroup := p.plus_medial up square first (m.commute p.origin s) mid
  obtain ⟨_,two⟩ := m.sum_exists p.origin one.radial one.radial
  obtain ⟨_,three⟩ := m.sum_exists p.origin two.1 one.radial
  obtain ⟨_,twice⟩ := p.product two.1 rr
  obtain ⟨_,triple⟩ := p.product three.1 rr
  have double := p.right_dist two (p.unit_left rr) (p.unit_left rr) twice
  have sum := p.plus_medial mid double second (m.commute p.origin nextSquare) total
  have timesThree := p.right_dist (m.commute p.origin three) (p.unit_left rr) twice triple
  have shifted := p.plus_medial (m.plus_zero up.1 p.origin) timesThree regroup
    (m.commute p.origin (m.plus_zero double.1 p.origin)) sum
  have mt := mark_add p one one two
  have nz := no_return p a mt ((p.incidence.projective_plus p.moves _ _ _).mpr three)
  intro _ _ w
  exact center_cancel p triple nz (mark_central p (mark_add p mt one three))
    (center_sub p shifted (center_add p up (h xx cube) (mark_central p one)) (h dd nextCube)) w

theorem of_central_cubes : Abelian Q e f := by
  intro d y z dy
  have m := Seed.moves p.incidence p.moves
  have one := depth_unit p
  have rd := (product_axes dy).1
  obtain ⟨_,pred⟩ := m.solve p.origin one.radial rd
  have s := m.commute p.origin pred
  obtain ⟨_,t⟩ := m.sum_exists p.origin rd one.radial
  obtain ⟨_,xd⟩ := p.product ((p.incidence.projective_plus p.moves _ _ _).mpr s).1 rd
  obtain ⟨_,dd⟩ := p.product rd rd
  obtain ⟨_,dt⟩ := p.product rd t.1
  obtain ⟨_,two⟩ := m.sum_exists p.origin one.radial one.radial
  obtain ⟨_,twice⟩ := p.product two.1 rd
  have prod := p.right_dist s xd (p.unit_left rd) dd
  have nextProd := p.left_dist t dd (p.unit_right rd) dt
  have plus := p.right_dist two (p.unit_left rd) (p.unit_left rd) twice
  have diff := p.plus_medial (m.plus_zero (product_axis xd) p.origin) plus prod
    (m.commute p.origin (m.plus_zero rd p.origin)) nextProd
  have nz := no_return p a one ((p.incidence.projective_plus p.moves _ _ _).mpr two)
  exact center_cancel p twice nz (mark_central p (mark_add p one one two))
    (center_sub p diff (center_successive p a h s xd) (center_successive p a h t dt)) dy

#print axioms InCenter
#print axioms center_add
#print axioms center_sub
#print axioms center_cancel
#print axioms center_successive
#print axioms of_central_cubes
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
