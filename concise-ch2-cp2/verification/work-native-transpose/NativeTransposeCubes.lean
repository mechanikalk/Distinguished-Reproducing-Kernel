import NativeTranslationDual

/-! Three consecutive cubic readings determine the initial point. The differences
use distributivity on both sides and require no commutation hypothesis. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}


def CubeMatch (Q : X → X → Prop) (e x y : X) :=
  ∃ z, Cube Q e x z ∧ Cube Q e y z

variable (p : Spine Q e f o)
include p

theorem cube_plus_unit (two : Plus Q e f e e k) (three : Plus Q e f k e n)
    (s : Plus Q e f x e a) (xa : Times Q e f x a r)
    (h : Cube Q e x l) (g : Cube Q e a t)
    (up : Plus Q e f l e q) (triple : Times Q e f n r w) : Plus Q e f q w t := by
  have m := Seed.moves p.incidence p.moves
  have mul := p.incidence.projective_times p.moves
  obtain ⟨_,sq,cu⟩ := h
  obtain ⟨_,sq',cu'⟩ := g
  have rx := (product_axes xa).1
  have rr := product_axis xa
  obtain ⟨_,rX⟩ := p.product rr rx
  obtain ⟨_,rA⟩ := p.product rr s.1
  have left := p.left_dist s ((mul _ _ _).mp sq) (p.unit_right rx) xa
  have right := p.right_dist s xa (p.unit_left s.1) ((mul _ _ _).mp sq')
  have first := p.right_dist left ((mul _ _ _).mp cu) ((mul _ _ _).mp sq) rX
  have second := p.left_dist s rX (p.unit_right rr) rA
  have total := p.right_dist right rA ((mul _ _ _).mp sq') ((mul _ _ _).mp cu')
  obtain ⟨_,mid⟩ := m.sum_exists p.origin first.1 s.1
  have regroup := p.plus_medial up left first (m.commute p.origin s) mid
  obtain ⟨_,twice⟩ := p.product two.1 rr
  have double := p.right_dist two (p.unit_left rr) (p.unit_left rr) twice
  have sum := p.plus_medial mid double second (m.commute p.origin right) total
  have timesThree := p.right_dist (m.commute p.origin three) (p.unit_left rr) twice triple
  exact p.plus_medial (m.plus_zero up.1 p.origin) timesThree regroup
    (m.commute p.origin (m.plus_zero double.1 p.origin)) sum

theorem cube_match_products (two : Plus Q e f e e k) (three : Plus Q e f k e n)
    (nz : ¬ Origin Q n) (l : Plus Q e f x e a) (r : Plus Q e f y e b)
    (h : CubeMatch Q e x y) (i : CubeMatch Q e a b)
    (xa : Times Q e f x a u) (yb : Times Q e f y b v) : u=v := by
  have m := Seed.moves p.incidence p.moves
  obtain ⟨_,hx,hy⟩ := h
  obtain ⟨_,ha,hb⟩ := i
  have base := hx
  obtain ⟨_,_,cx⟩ := base
  obtain ⟨_,up⟩ := m.sum_exists p.origin
    (product_axis ((p.incidence.projective_times p.moves _ _ _).mp cx)) (depth_unit p).radial
  obtain ⟨_,triple⟩ := p.product three.1 (product_axis xa)
  obtain ⟨_,triple'⟩ := p.product three.1 (product_axis yb)
  have left := cube_plus_unit p two three l xa hx ha up triple
  have right := cube_plus_unit p two three r yb hy hb up triple'
  exact cancel_factor p.incidence.rays nz triple ((m.cancel p.origin left right).symm ▸ triple')

theorem successive_products_step (two : Plus Q e f e e k)
    (s : Plus Q e f x e a) (s' : Plus Q e f a e u)
    (xa : Times Q e f x a r) (au : Times Q e f a u t)
    (twice : Times Q e f k a w) : Plus Q e f r w t := by
  have m := Seed.moves p.incidence p.moves
  obtain ⟨_,aa⟩ := p.product s.1 s.1
  have prod := p.right_dist s xa (p.unit_left s.1) aa
  have nextProd := p.left_dist s' aa (p.unit_right s.1) au
  have plus := p.right_dist two (p.unit_left s.1) (p.unit_left s.1) twice
  exact p.plus_medial (m.plus_zero (product_axis xa) p.origin) plus prod
    (m.commute p.origin (m.plus_zero s.1 p.origin)) nextProd

theorem three_cubes (anc : Anchor Q e) (l : Plus Q e f x e a) (r : Plus Q e f y e b)
    (l' : Plus Q e f a e u) (r' : Plus Q e f b e v)
    (h : CubeMatch Q e x y) (i : CubeMatch Q e a b) (j : CubeMatch Q e u v) : x=y := by
  have m := Seed.moves p.incidence p.moves
  have one := depth_unit p
  have add := p.incidence.projective_plus p.moves
  obtain ⟨_,two⟩ := m.sum_exists p.origin one.radial one.radial
  obtain ⟨_,three⟩ := m.sum_exists p.origin two.1 one.radial
  have nz₂ := no_return p anc one ((add _ _ _).mpr two)
  have nz₃ := no_return p anc (mark_add p one one two) ((add _ _ _).mpr three)
  obtain ⟨_,xa⟩ := p.product ((add _ _ _).mpr l).1 l.1
  obtain ⟨_,yb⟩ := p.product ((add _ _ _).mpr r).1 r.1
  obtain ⟨_,au⟩ := p.product l.1 l'.1
  obtain ⟨_,bv⟩ := p.product r.1 r'.1
  obtain rfl := cube_match_products p two three nz₃ l r h i xa yb
  obtain rfl := cube_match_products p two three nz₃ l' r' i j au bv
  obtain ⟨_,ta⟩ := p.product two.1 l.1
  obtain ⟨_,tb⟩ := p.product two.1 r.1
  obtain rfl := m.cancel p.origin (successive_products_step p two l l' xa au ta)
    (successive_products_step p two r r' yb bv tb)
  obtain rfl := cancel_factor p.incidence.rays nz₂ ta tb
  exact m.cancel p.origin (m.commute p.origin l) (m.commute p.origin r)

#print axioms CubeMatch
#print axioms cube_plus_unit
#print axioms cube_match_products
#print axioms successive_products_step
#print axioms three_cubes
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
