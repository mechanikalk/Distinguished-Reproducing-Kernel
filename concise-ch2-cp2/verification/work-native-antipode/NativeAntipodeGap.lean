import NativeAntipodeDecompose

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

variable {d : X}
variable (p : Spine Q e f o)
include p

/- Project away the component in the second direction. The only exchange
of factors uses centrality of the second diagonal, a scalar norm. -/
theorem gap_determinant (anc : Anchor Q e) (m : NormsCentral Q e f)
    (xx : Projective.pairing Q e x x a) (yy : Projective.pairing Q e y y b)
    (xy : Projective.pairing Q e x y c) (yx : Projective.pairing Q e y x d)
    (ab : Times Q e f a b u) (cd : Times Q e f c d v) :
    ∃ z, SquareValue Q e f z ∧ Plus Q e f v z u := by
  have coeff : ∃ t, Radial Q e t ∧ Times Q e f t b c := by
    rcases p.split yy.1 with h|n
    · obtain rfl := p.pin h
      obtain rfl := p.pin (diagonal_zero p anc yy)
      obtain rfl := pair_unique p xy (pair_origin p x)
      exact ⟨_,zero_axis p.origin,p.times_zero_left (zero_axis p.origin)⟩
    obtain ⟨_,rt,tb,_⟩ := p.divide_right yy.1 n xy.1
    exact ⟨_,rt,tb⟩
  obtain ⟨t,rt,tb⟩ := coeff
  obtain ⟨_,td⟩ := p.product rt yx.1
  obtain ⟨_,r,h⟩ := gap_project p anc xx yy xy yx tb td
  have norm := diagonal_square p anc yy
  obtain ⟨_,_,adj,sq⟩ := id norm
  obtain ⟨_,bd⟩ := p.product yy.1 yx.1
  have db := m adj sq yx.1 bd
  have tdb := p.associate td db (commute_reassociate p tb bd cd)
  obtain ⟨_,rb⟩ := p.product ((p.incidence.projective_plus p.moves _ _ _).mpr h).2.1 yy.1
  exact ⟨_,square_product p m r norm rb,p.right_dist h tdb rb ab⟩

theorem gap_expand (ea : Plus Q e f e a x) (eb : Plus Q e f e b y)
    (prod : Times Q e f x y v) (sum : Plus Q e f a b c)
    (offset : Plus Q e f e c w) (ab : Times Q e f a b u) : Plus Q e f w u v := by
  have ops := Seed.moves p.incidence p.moves
  have rb := (product_axes ab).2
  obtain ⟨_,xb⟩ := p.product ea.1 rb
  have linear := p.left_dist eb (p.unit_right ea.1) xb prod
  have right := p.right_dist ea (p.unit_left rb) ab xb
  obtain ⟨_,l⟩ := ops.sum_exists p.origin ea.1 rb
  obtain rfl := p.plus_assoc ea sum l offset
  obtain ⟨_,r⟩ := ops.sum_exists p.origin l.1 (product_axis ab)
  exact p.plus_assoc l right r linear ▸ r

omit p in
theorem represented_gap (h : FactorGeometry Q e f o) (m : NormsCentral Q e f)
    (xx : Projective.form Q e true x x a) (yy : Projective.form Q e true y y b)
    (xy : Projective.form Q e true x y c) (yx : Projective.form Q e true y x d)
    (den : Times Q e f a b u) (cross : Times Q e f c d v) :
    ∃ z, SquareValue Q e f z ∧ Plus Q e f v z u := by
  have p := h.spine
  have ops := Seed.moves p.incidence p.moves
  have conv := p.incidence.projective_plus p.moves
  obtain ⟨_,i,ei⟩ := xx
  obtain ⟨_,j,ej⟩ := yy
  obtain ⟨_,k,ek⟩ := xy
  obtain ⟨_,l,el⟩ := yx
  obtain ⟨_,ij⟩ := p.product i.1 j.1
  obtain ⟨_,kl⟩ := p.product k.1 l.1
  obtain ⟨_,sij⟩ := ops.sum_exists p.origin i.1 j.1
  obtain ⟨_,skl⟩ := ops.sum_exists p.origin k.1 l.1
  obtain ⟨_,r,dist⟩ := gap_distance p h.anchor i j k l sij skl
  obtain ⟨_,s,det⟩ := gap_determinant p h.anchor m i j k l ij kl
  obtain ⟨_,es⟩ := ops.sum_exists p.origin (a:=e) (.inl rfl) skl.1
  obtain ⟨_,et⟩ := ops.sum_exists p.origin (a:=e) (.inl rfl) sij.1
  have inc := p.plus_medial es
    (ops.commute p.origin (ops.plus_zero ((conv _ _ _).mpr dist).2.1 p.origin))
    (ops.plus_zero (.inl rfl) p.origin) dist et
  have lo := gap_expand p ((conv _ _ _).mp ek) ((conv _ _ _).mp el) cross skl es kl
  have hi := gap_expand p ((conv _ _ _).mp ei) ((conv _ _ _).mp ej) den sij et ij
  obtain ⟨_,add⟩ := ops.sum_exists p.origin ((conv _ _ _).mpr dist).2.1 ((conv _ _ _).mpr det).2.1
  exact ⟨_,square_sum p h.anchor r s add,p.plus_medial lo add inc det hi⟩

#print axioms gap_determinant
#print axioms gap_expand
#print axioms represented_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
