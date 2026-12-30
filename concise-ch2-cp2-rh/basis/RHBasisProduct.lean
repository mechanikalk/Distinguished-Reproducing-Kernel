import RHBasisSumRational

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

/-- A coefficient pair contributes its product at the summed index,
    and contributes zero at every other index. -/
def BasisProductCell (Q : X → X → Prop) (e o : X) (A B : X → X → Prop) (i j k z : X) :=
  (IntrinsicSum Q i j k ∧ ∃ a b, A i a ∧ B j b ∧ am_mul Q e o a b z) ∨
    (¬ IntrinsicSum Q i j k ∧ z = o)

/-- Cauchy product. Each coefficient uses the same two input enumerations. -/
def BasisProduct (Q : X → X → Prop) (e o : X) (H G : (X → X → Prop) → X → Prop)
    (A B : X → X → Prop) (k z : X) :=
  H (fun i => G (fun j => BasisProductCell Q e o A B i j k)) z

theorem basis_product_cell (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (va : BasisVector Q e o I A) (vb : BasisVector Q e o J B) (hi : I i) (k : X) :
    BasisVector Q e o J (fun j => BasisProductCell Q e o A B i j k) := by
  intro j hj
  obtain ⟨⟨a,ia⟩,ra,sa⟩ := va i hi
  obtain ⟨⟨b,jb⟩,rb,sb⟩ := vb j hj
  have aa := ra a ia
  obtain ⟨c,ab,_⟩ := am_total w (zr_axis w aa) b
  obtain ⟨d,ij⟩ := (an_group w).reversible.toProbeSum.total i j
  rcases hs_row_cases w d k with hit|miss
  · have ik := (ag_rows w am_refl am_refl hit).mp ij
    have unique : ∀ y, BasisProductCell Q e o A B i j k y → y = c := by
      intro y hy
      obtain ⟨_,p,q,ip,jq,pq⟩ := hy.resolve_right (fun no => no.1 ik)
      cases sa p a ip ia
      cases sb q b jq jb
      exact pin (rw_exact pin (am_closed w ab (zr_axis w (rb _ jb))))
        (am_congr w pq ab am_refl am_refl)
    refine ⟨⟨c,.inl ⟨ik,a,b,ia,jb,ab⟩⟩,?_,fun p q hp hq => (unique p hp).trans (unique q hq).symm⟩
    intro y hy
    exact (unique y hy).symm ▸ zr_mul w aa (rb _ jb) ab
  have no := fun ik => miss ((an_group w).single ij ik)
  have unique := fun y (hy : BasisProductCell Q e o A B i j k y) =>
    (hy.resolve_left (fun pos => no pos.1)).2
  refine ⟨⟨o,.inr ⟨no,rfl⟩⟩,?_,fun p q hp hq => (unique p hp).trans (unique q hq).symm⟩
  intro y hy
  exact zr_whole w (.inl (rc_null (by
    cases unique y hy
    exact am_refl)))

theorem basis_product_fold (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (sum : IndexSum Q o I H) (va : BasisVector Q e o I A) :
    (∃ x, H A x) ∧ (∀ x, H A x → ZRational Q e o x) ∧
    ∀ x y, H A x → H A y → x = y := by
  have rat : ∀ x, H A x → ZRational Q e o x :=
    fun _ => basis_sum_rational (A:=A) w sum (fun i a hi => (va i hi).2.1 a)
  refine ⟨index_total w sum (fun i hi => (va i hi).1),rat,?_⟩
  intro x y hx hy
  refine pin (rw_exact pin (zr_axis w (rat y hy))) (index_single w sum ?_ hx hy)
  intro i a b hi ia ib
  cases (va i hi).2.2 a b ia ib
  exact am_refl

theorem basis_product_vector (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (left : IndexSum Q o I H) (right : IndexSum Q o J G)
    (va : BasisVector Q e o I A) (vb : BasisVector Q e o J B) :
    BasisVector Q e o N (BasisProduct Q e o H G A B) := by
  intro k _
  exact basis_product_fold w pin left (A:=fun i => G (fun j => BasisProductCell Q e o A B i j k))
    (fun i hi => basis_product_fold w pin right (basis_product_cell w pin va vb hi k))

#print axioms BasisProductCell
#print axioms BasisProduct
#print axioms basis_product_cell
#print axioms basis_product_fold
#print axioms basis_product_vector
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
