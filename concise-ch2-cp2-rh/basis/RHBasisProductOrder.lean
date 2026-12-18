import RHBasisProduct
import RHBasisSum

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {a' b' c' : X}
variable {A B U V : X → X → Prop} {I J N : X → Prop}
variable {F G H : (X → X → Prop) → X → Prop}

/-- Changing the enumeration of either coefficient vector has no effect
    at any degree, even for general multivalued input relations. -/
theorem basis_product_order (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    {I' J' : X → Prop} {H' G' : (X → X → Prop) → X → Prop}
    (left : IndexSum Q o I H) (right : IndexSum Q o J G)
    (left' : IndexSum Q o I' H') (right' : IndexSum Q o J' G')
    (li : ∀ i, I i ↔ I' i) (rj : ∀ j, J j ↔ J' j)
    (prod : BasisProduct Q e o H G A B k y) :
    BasisProduct Q e o H' G' A B k y := by
  unfold BasisProduct at prod ⊢
  refine basis_sum_same w pin left left' li ?_
  refine index_map left prod ?_
  intro i z _ row
  exact basis_sum_same w pin right right' rj row

/-- Interchanging the two input polynomials preserves each coefficient. -/
theorem basis_product_swap (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (left : IndexSum Q o I H) (right : IndexSum Q o J G)
    (vb : BasisVector Q e o J B) (prod : BasisProduct Q e o H G A B k y) :
    BasisProduct Q e o G H B A k y := by
  unfold BasisProduct at prod ⊢
  have swapped := index_exchange_forward (U:=fun i j => BasisProductCell Q e o A B i j k)
    w pin left right prod
  refine index_map right swapped ?_
  intro j z hj col
  refine index_map left col ?_
  intro i r _ cell
  rcases cell with ⟨ij,a,b,ia,jb,ab⟩|⟨miss,ro⟩
  · exact .inl ⟨an_swap w ij,b,a,jb,ia,aq_comm w ab (zr_axis w ((vb j hj).2.1 b jb))⟩
  exact .inr ⟨fun ji => miss (an_swap w ji),ro⟩

#print axioms basis_product_order
#print axioms basis_product_swap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
