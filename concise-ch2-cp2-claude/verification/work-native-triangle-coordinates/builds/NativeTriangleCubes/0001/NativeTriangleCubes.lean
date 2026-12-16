import NativeTriangleBase

/-! Two successive differences of cubes detect centrality of a fixed scalar. -/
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
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}


theorem cubes_successive (p : Spine Q e f o) (anc : Anchor Q e) (rt : Radial Q e t)
    (comm : ∀ {a z}, Cube Q e a z → CommutesAt Q e f t z)
    (s : Plus Q e f x e d) (xd : Times Q e f x d r) : CommutesAt Q e f t r := by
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
  have nz := no_return p anc mt ((p.incidence.projective_plus p.moves _ _ _).mpr three)
  have mul := p.incidence.projective_times p.moves
  have unit : CommutesAt Q e f t e := ⟨_,p.unit_right rt,p.unit_left rt⟩
  have left := comm ⟨_,(mul _ _ _).mpr xx,(mul _ _ _).mpr cube⟩
  have right := comm ⟨_,(mul _ _ _).mpr dd,(mul _ _ _).mpr nextCube⟩
  exact commute_factor p nz triple (skew_sum p three (skew_sum p two unit unit) unit)
    (commute_remainder p shifted (skew_sum p up left unit) right)

theorem cubes_central (p : Spine Q e f o) (anc : Anchor Q e) (rt : Radial Q e t)
    (comm : ∀ {a z}, Cube Q e a z → CommutesAt Q e f t z) : ScalarCentre Q e f t := by
  intro d z td
  have m := Seed.moves p.incidence p.moves
  have one := depth_unit p
  have rd := (product_axes td).2
  obtain ⟨_,pred⟩ := m.solve p.origin one.radial rd
  have s := m.commute p.origin pred
  obtain ⟨_,step⟩ := m.sum_exists p.origin rd one.radial
  obtain ⟨_,xd⟩ := p.product ((p.incidence.projective_plus p.moves _ _ _).mpr s).1 rd
  obtain ⟨_,dd⟩ := p.product rd rd
  obtain ⟨_,dt⟩ := p.product rd step.1
  obtain ⟨_,plus⟩ := m.sum_exists p.origin rd rd
  have prod := p.right_dist s xd (p.unit_left rd) dd
  have nextProd := p.left_dist step dd (p.unit_right rd) dt
  have diff := p.plus_medial (m.plus_zero (product_axis xd) p.origin) plus prod
    (m.commute p.origin (m.plus_zero rd p.origin)) nextProd
  obtain ⟨_,td',dt'⟩ := skew_halve p rt plus
    (commute_remainder p diff (cubes_successive p anc rt comm s xd)
      (cubes_successive p anc rt comm step dt))
  exact p.incidence.rays.single td' td ▸ dt'

#print axioms cubes_successive
#print axioms cubes_central
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
