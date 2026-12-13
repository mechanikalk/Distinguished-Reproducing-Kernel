import NativeIntrinsicTestGeometry

/-! The ordered denominator is invariant under both kinds of transport. Reversing the two cross factors needs only centrality of scalar norms. -/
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

theorem transport_measurement (v : RowGraph Q e f o A)
    (src : ∀ x, ∃ u, D x u) (dst : ∀ u, ∃ x, D x u)
    (same : ∀ {x y u w}, D x u → D y w → ∀ q t,
      RowMeasure Q e f o x y q t ↔ RowMeasure Q e f o u w q t) : Transport A D := by
  refine ⟨src,dst,?_⟩
  intro x y u w l r z
  rcases v with g|g
  · exact (g x y z).trans ((exists_congr fun t => same l r z t).trans (g u w z).symm)
  exact (g x y z).trans ((exists_congr fun q => same l r q z).trans (g u w z).symm)

theorem form_to_reading (h : FactorGeometry Q e f o) (v : RowGraph Q e f o A)
    (d : Transport (Projective.form Q e true) D) : Transport A D := by
  refine transport_measurement v d.1 d.2.1 ?_
  intro x y u w l r q t
  have p := h.spine
  obtain ⟨_,ra,xx,_⟩ := form_value p true x x
  obtain ⟨_,rb,yy,_⟩ := form_value p true y y
  obtain ⟨_,rc,xy,_⟩ := form_value p true x y
  obtain ⟨_,rd,yx,_⟩ := form_value p true y x
  obtain ⟨_,den⟩ := p.product ra rb
  obtain ⟨_,cross⟩ := p.product rc rd
  exact (measure_balance p h.anchor xx yy xy yx den cross).trans
    (measure_balance p h.anchor ((d.2.2 l l _).mp xx) ((d.2.2 r r _).mp yy)
      ((d.2.2 l r _).mp xy) ((d.2.2 r l _).mp yx) den cross).symm

theorem central_cross_reading (h : FactorGeometry Q e f o) (v : RowGraph Q e f o A)
    (m : NormsCentral Q e f) (d : Crosses (Projective.form Q e true) D) :
    Transport A D := by
  refine transport_measurement v d.1 d.2.1 ?_
  intro x y u w l r q t
  have p := h.spine
  obtain ⟨_,ra,xx,_⟩ := form_value p true x x
  obtain ⟨_,rb,yy,_⟩ := form_value p true y y
  obtain ⟨_,rc,xy,_⟩ := form_value p true x y
  obtain ⟨_,rd,yx,_⟩ := form_value p true y x
  obtain ⟨_,den⟩ := p.product ra rb
  obtain ⟨_,cross⟩ := p.product rc rd
  have rev := reverse_square p m (form_hermitian p xy yx) cross
  exact (measure_balance p h.anchor xx yy xy yx den cross).trans
    (measure_balance p h.anchor ((d.2.2 l l _).mp xx) ((d.2.2 r r _).mp yy)
      ((d.2.2 r l _).mp yx) ((d.2.2 l r _).mp xy) den rev).symm

theorem reversed_to_reading (h : FactorGeometry Q e f o) (v : RowGraph Q e f o A)
    (c : Abelian Q e f) (d : Crosses (Projective.form Q e true) D) : Transport A D :=
  central_cross_reading h v (fun _ _ _ t => c t) d

#print axioms transport_measurement
#print axioms form_to_reading
#print axioms central_cross_reading
#print axioms reversed_to_reading
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
