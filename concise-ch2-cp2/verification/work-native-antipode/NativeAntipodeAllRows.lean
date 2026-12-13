import NativeAntipodeBalance
import NativeAntipodePerp
import NativeAntipodeProduct

/-! Translate the row by a perpendicular vector of the required length. Only the represented diagonal needs to commute with the translated factor. -/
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

theorem all_rows (p : Spine Q e f o) (anc : Anchor Q e) (m : NormsCentral Q e f)
    (sw : SquareValue Q e f w) (add : Plus Q e f e w k) (tk : Times Q e f t k e)
    (shift : PointShift Q o t q e) (r : X) : ∃ s, RowMeasure Q e f o r s q t := by
  obtain ⟨a,ra,rr,_⟩ := form_value p true r r
  have sa : SquareValue Q e f a := by
    obtain ⟨_,g,l⟩ := rr
    exact square_sum p anc ⟨_,_,adjoint_unit p,p.unit_left (.inl rfl)⟩
      (diagonal_square p anc g) ((p.incidence.projective_plus p.moves _ _ _).mp l)
  obtain ⟨_,wa⟩ := p.product ((p.incidence.projective_plus p.moves _ _ _).mpr add).2.1 ra
  obtain ⟨y,yy,ry⟩ := perpendicular_square p anc r (square_product p m sw sa wa)
  obtain ⟨s,sum⟩ := sum_full p r y
  have ops := Seed.moves p.incidence p.moves
  have rs := form_translation p rr ry sum (ops.plus_zero ra p.origin)
  obtain ⟨_,_,sr,_⟩ := form_value p true s r
  obtain rfl := adjoint_unique p (form_hermitian p rs sr) (form_hermitian p rr rr)
  have sy := add_first p sum ry yy (ops.commute p.origin (ops.plus_zero yy.1 p.origin))
  obtain ⟨_,ka⟩ := p.product add.1 ra
  have ss := form_translation p sr sy sum (p.right_dist add (p.unit_left ra) wa ka)
  obtain ⟨_,aa⟩ := p.product ra ra
  obtain ⟨_,den⟩ := p.product ra (product_axis ka)
  obtain ⟨_,_,d,u⟩ := sa
  have order := commute_reassociate p ka aa (m d u (product_axis ka) den)
  exact ⟨s,(measure_balance p anc rr ss rs sr den aa).mpr ⟨p.inverse_undo tk order,shift⟩⟩

#print axioms all_rows
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
