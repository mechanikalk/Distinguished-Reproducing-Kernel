import RHFormBound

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

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool}
variable {A B C E F G H I J N R S T U V W Y Z : X}

/-- Complete the square around a self-adjoint scalar i.
    Here t=a+a* and v=|a|²+i². -/
theorem diagonal_offset (w : rw_marked Q e o f M D P)
    (fixed : am_star Q e o i i) (star : am_star Q e o a b)
    (ii : am_mul Q e o i i k) (ab : am_mul Q e o a b s)
    (tr : IntrinsicSum Q a b t) (it : am_mul Q e o i t l) (sum : IntrinsicSum Q s k v) :
    ∃ p, ro_real_square Q e o p ∧ IntrinsicSum Q l p v ∧ (SameRow Q p o ↔ SameRow Q a i) := by
  have ri := am_star_axis w fixed
  obtain ⟨_,ia,_⟩ := am_total w ri a
  obtain ⟨_,ib,_⟩ := am_total w ri b
  obtain ⟨x,p,ix,xx,zero⟩ := plane_distance w a i
  have aa := norm_pair_axis w (p:=a) (n:=s) ⟨b,star,ab⟩
  have dd := norm_pair_axis w (p:=i) (n:=k) ⟨i,fixed,ii⟩
  have ad := hs_pair_product w fixed (aq_comm w ia (am_star_axis w star))
  have da := hs_pair_product w (am_star_rev w star) ib
  exact ⟨p,ro_diag w xx,plane_gap w aa dd ix xx ad da sum (ag_distrib w tr ia ib it),zero⟩

/-- The product of the first diagonal with the real trace loss is
    exactly the determinant plus the squared distance to that diagonal. -/
theorem diagonal_balance (w : rw_marked Q e o f M D P)
    (pi : ro_positive Q e o i) (rj : Aligned Q e j) (star : am_star Q e o a b)
    (ij : am_mul Q e o i j r) (ab : am_mul Q e o a b s)
    (det : IntrinsicSum Q s g r) (ng : ro_real_square Q e o g)
    (sum : IntrinsicSum Q i j u) (tr : IntrinsicSum Q a b t) (loss : IntrinsicSum Q t d u) :
    (∃ p n, ro_real_square Q e o p ∧ (SameRow Q p o ↔ SameRow Q a i) ∧
      am_mul Q e o i d n ∧ IntrinsicSum Q g p n) ∧
    ro_real_square Q e o d ∧ (SameRow Q d o ↔ SameRow Q g o ∧ SameRow Q a i) := by
  have total := (an_group w).reversible.toProbeSum.total
  have ri := ad_axis w ij
  obtain ⟨k,ii,_⟩ := am_total w ri i
  obtain ⟨l,it,_⟩ := am_total w ri t
  obtain ⟨m,iu,_⟩ := am_total w ri u
  obtain ⟨n,id',_⟩ := am_total w ri d
  obtain ⟨v,sk⟩ := total s k
  obtain ⟨p,np,lp,zero⟩ := diagonal_offset w (ro_self w pi.1) star ii ab tr it sk
  have vg := defect_assoc w (an_swap w sk) det (ag_distrib w sum ii ij iu)
  have gp := az_difference w vg (ag_distrib w loss it id' iu) lp
  have rd := az_diff_axis w (an_sum_axis w (am_star_axis w star) (am_star_axis w (am_star_rev w star)) tr)
    (an_sum_axis w ri rj sum) loss
  refine ⟨⟨p,n,np,zero,id',gp⟩,ro_quot w pi.1 (ro_add w ng np gp) pi.2 (aq_comm w id' rd),?_⟩
  constructor
  · intro z
    have nz := (am_zero w id').mpr (.inr z)
    obtain ⟨go,po⟩ := ro_proper w ng np ((ag_rows w am_refl am_refl nz).mp gp)
    exact ⟨go,zero.mp po⟩
  rintro ⟨go,ai⟩
  have nz := am_trans (am_rev ((rc_add_zero w (zero.mpr ai)).mp gp)) go
  exact ((am_zero w id').mp nz).resolve_left pi.2

#print axioms diagonal_offset
#print axioms diagonal_balance
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
