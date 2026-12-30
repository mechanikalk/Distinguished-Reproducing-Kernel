import RHBasisProductSpike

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

/-- First distribute the product over the two input enumerations.
    Insert each pair at its summed degree in the output enumeration. -/
theorem basis_product_grid (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (left : BandSegment Q e o a a' I H) (right : BandSegment Q e o b b' J G)
    (target : BandSegment Q e o c c' N F) (ab : IntrinsicSum Q a b c) (rx : Aligned Q e x)
    (one : BasisEval Q e o H A x u) (two : BasisEval Q e o G B x v)
    (uv : am_mul Q e o u v y) :
    H (fun i => G (fun j => F (BasisProductTerm Q e o A B x i j))) y := by
  unfold BasisEval at one two
  have rv : Aligned Q e v := by
    refine index_axis w right.1 ?_ two
    rintro _ _ _ ⟨_,_,_,power,prod⟩
    exact am_closed w prod (rpow_axis w power)
  refine index_mul w pin left.1 one (aq_comm w uv rv) ?_
  rintro i m z hi ⟨r,p,ir,pi,rp⟩ vm
  refine index_mul w pin right.1 two (aq_comm w vm (am_closed w rp (rpow_axis w pi))) ?_
  rintro j n t hj ⟨s,q,js,qj,sq⟩ mn
  obtain ⟨k,ij⟩ := (an_group w).reversible.toProbeSum.total i j
  obtain ⟨ci,ia⟩ := (left.2.1 i).mp hi
  obtain ⟨cj,jb⟩ := (right.2.1 j).mp hj
  have hk := (target.2.1 k).mpr ⟨count_add w ci cj ij,basis_product_within w ia jb ij ab⟩
  exact basis_product_spike w pin target rx ij hk ir js pi qj rp sq mn

/-- Move the output degree to the outer sum in two finite exchanges. -/
theorem basis_product_exchange (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (left : IndexSum Q o I H) (right : IndexSum Q o J G) (target : IndexSum Q o N F)
    (grid : H (fun i => G (fun j => F (BasisProductTerm Q e o A B x i j))) y) :
    F (fun k => H (fun i => G (fun j => BasisProductTerm Q e o A B x i j k))) y := by
  refine index_exchange_forward (U:=fun i k => G (fun j => BasisProductTerm Q e o A B x i j k))
    w pin left target ?_
  refine index_map left grid ?_
  intro i z _ row
  exact index_exchange_forward (U:=BasisProductTerm Q e o A B x i) w pin right target row

/-- Each monomial value factors out of the double sum for that degree.
    This includes evaluation at zero. -/
theorem basis_product_eval (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (left : BandSegment Q e o a a' I H) (right : BandSegment Q e o b b' J G)
    (target : BandSegment Q e o c c' N F) (ab : IntrinsicSum Q a b c) (rx : Aligned Q e x)
    (one : BasisEval Q e o H A x u) (two : BasisEval Q e o G B x v)
    (uv : am_mul Q e o u v y) :
    BasisEval Q e o F (BasisProduct Q e o H G A B) x y := by
  have grid := basis_product_grid w pin left right target ab rx one two uv
  have outer := basis_product_exchange w pin left.1 right.1 target.1 grid
  unfold BasisEval
  refine index_map target.1 outer ?_
  intro k t hk row
  obtain ⟨p,rp,power,unique⟩ := rpow_total w rx ((target.2.1 k).mp hk).1
  have take : ∃ d, BasisProduct Q e o H G A B k d ∧ am_mul Q e o d p t := by
    refine basis_product_unmul (U:=fun i => G (fun j => BasisProductCell Q e o A B i j k))
      w left.1 rp row ?_
    intro i r _ col
    refine basis_product_unmul (U:=fun j => BasisProductCell Q e o A B i j k) w right.1 rp col ?_
    rintro j z _ ⟨d,q,cell,other,dq⟩
    exact ⟨d,cell,am_move w dq am_refl (unique q other) am_refl⟩
  obtain ⟨d,read,dt⟩ := take
  exact ⟨d,p,read,power,dt⟩

#print axioms basis_product_grid
#print axioms basis_product_exchange
#print axioms basis_product_eval
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
