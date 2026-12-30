import RHBasisDegrees

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c a' b' c' d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W : X → X → Prop} {I J N : X → Prop}
variable {F G H : (X → X → Prop) → X → Prop}

/-- Allow new enumerations for both inputs and for the result.
    The original vector remains an expansion on the new interval. -/
theorem basis_transfer (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    {I' J' N' : X → Prop} {H' G' F' : (X → X → Prop) → X → Prop}
    (left : BandSegment Q e o a a' I H) (right : BandSegment Q e o b b' J G)
    (target : BandSegment Q e o c c' N F)
    (left' : BandSegment Q e o a i I' H') (right' : BandSegment Q e o b j J' G')
    (target' : BandSegment Q e o c k N' F')
    (exp : BasisExpansion Q e o N F (BasisProduct Q e o H G (BasisEntry Q e o a) (BasisEntry Q e o b)) A) :
    BasisExpansion Q e o N' F' (BasisProduct Q e o H' G' (BasisEntry Q e o a) (BasisEntry Q e o b)) A := by
  have h := basis_move w pin target.1 target'.1
    (fun r => (target.2.1 r).trans (target'.2.1 r).symm) exp
  refine ⟨h.1,?_⟩
  intro r hr x cx
  exact h.2 r hr x (basis_product_order w pin left'.1 right'.1 left.1 right.1
    (fun r => (left'.2.1 r).trans (left.2.1 r).symm)
    (fun r => (right'.2.1 r).trans (right.2.1 r).symm) cx)

/-- Any second expansion has the same weights, including when all
    three orders of summation have changed. -/
theorem basis_weights (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    {I' J' N' : X → Prop} {H' G' F' : (X → X → Prop) → X → Prop}
    (left : BandSegment Q e o a a' I H) (right : BandSegment Q e o b b' J G)
    (target : BandSegment Q e o c c' N F)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) (ab : IntrinsicSum Q a b c)
    (exp : BasisExpansion Q e o N F (BasisProduct Q e o H G (BasisEntry Q e o a) (BasisEntry Q e o b)) A)
    (left' : BandSegment Q e o a i I' H') (right' : BandSegment Q e o b j J' G')
    (target' : BandSegment Q e o c k N' F')
    (other : BasisExpansion Q e o N' F' (BasisProduct Q e o H' G' (BasisEntry Q e o a) (BasisEntry Q e o b)) B) :
    ∀ r, N r → ∀ x, A r x ↔ B r x := by
  have va := basis_column (I:=I) w pin ha (fun r h => ((left.2.1 r).mp h).1)
  have vb := basis_column (I:=J) w pin hb (fun r h => ((right.2.1 r).mp h).1)
  obtain ⟨_,_,only⟩ := basis_solve w pin (count_add w ha hb ab) target _
    (basis_product_vector w pin left.1 right.1 va vb)
  have copy := basis_transfer w pin left' right' target' left right target other
  exact fun r hr x => (only A exp r hr x).symm.trans (only B copy r hr x)

/-- The same weights also expand the product with the factors reversed. -/
theorem basis_swap (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (left : BandSegment Q e o a a' I H) (right : BandSegment Q e o b b' J G)
    (ha : rc_count Q e o a)
    (exp : BasisExpansion Q e o N F (BasisProduct Q e o H G (BasisEntry Q e o a) (BasisEntry Q e o b)) A) :
    BasisExpansion Q e o N F
      (BasisProduct Q e o G H (BasisEntry Q e o b) (BasisEntry Q e o a)) A := by
  have va := basis_column (I:=I) w pin ha (fun i h => ((left.2.1 i).mp h).1)
  exact ⟨exp.1,fun j hj x cx => exp.2 j hj x (basis_product_swap w pin right.1 left.1 va cx)⟩

#print axioms basis_transfer
#print axioms basis_weights
#print axioms basis_swap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
