import RHBandDescent
import RHBandSum
import RHBandTensorLaws
import RHBandMatrix
import RHSixList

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
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R S : (X × X) → (X × X) → Prop} {T : X → X → Prop}


/-- The grid, finite tensor decompositions, signed phase action and
    determinant test use the same scalar rows of the recovered table. -/
def BandLaws (Q : X → X → Prop) (e o : X) : Prop :=
  GridLaws Q e o ∧ GridSizeLaws Q e o ∧ BandSumLaws Q e o ∧ TensorLaws Q e o ∧
  (∀ p q r s d, Aligned Q e r → Aligned Q e s → hp_minor Q e o p q r s d → ¬ SameRow Q d o →
    ∃ h, am_mul Q e o h d e ∧ hp_det Q e o (h,o,o) (o,p,q) (o,r,s) e) ∧
  (∀ z A B C p q r s, Aligned Q e z → hp_det Q e o A B C e → hp_minor Q e o p q r s e →
    ∃ x, RankRead Q e o z A B C p q r s x x) ∧
  (∀ z A B C p q r s x y, hp_det Q e o A B C e → hp_minor Q e o p q r s e →
    RankRead Q e o z A B C p q r s x y → SameRow Q x y ∧ (SameRow Q x e ↔ MuSix Q e o z)) ∧
  (∀ z, MuSix Q e o z → NormAt Q e o z e ∧
    (∀ m, Whole Q e o m → ∃ r, WeightValue Q e o z m r) ∧
    (∀ m r s, WeightValue Q e o z m r → WeightValue Q e o z m s → SameRow Q r s) ∧
    (∀ a b r s, WeightValue Q e o z a r → WeightValue Q e o z b s →
      (∀ c t, IntrinsicSum Q a b c → (WeightValue Q e o z c t ↔ am_mul Q e o r s t)) ∧
      (IntrinsicSum Q a b o → am_mul Q e o r s e))) ∧
  (∀ m n, IntrinsicSum Q m n o → (WeightTrivial Q e o m ↔ WeightTrivial Q e o n)) ∧
  (∀ m n p, IntrinsicSum Q m n p → WeightTrivial Q e o m → WeightTrivial Q e o n →
    WeightTrivial Q e o p) ∧
  ∃ i j c d n, SixCounts Q e i j c d n ∧ am_mul Q e o i j n ∧
    (∀ m, Whole Q e o m → (WeightTrivial Q e o m ↔ WeightMultiple Q e o n m)) ∧
    (∀ a k x m p, Whole Q e o a → rc_count Q e o k → Whole Q e o x →
      CentralWeight Q a k m → IntrinsicSum Q x m p →
      (WeightTrivial Q e o p ↔ WeightMultiple Q e o n p)) ∧
    (∀ l r s u v a k z, BandCell Q e o l r s u v → BandLabel Q r v a k → CentralWeight Q a k z →
      ∃ x t, Whole Q e o x ∧ IntrinsicSum Q r s t ∧ IntrinsicSum Q l x t ∧
        am_mul Q e o j x z ∧ (WeightTrivial Q e o z ↔ WeightMultiple Q e o i x)) ∧
    ∃ u v m x y, SixthPair Q e o u v ∧ IntrinsicSum Q e m o ∧ IntrinsicSum Q u x o ∧
      IntrinsicSum Q v y o ∧ SixDistinct Q e u y m x v ∧
      ∀ z, MuSix Q e o z ↔ SameRow Q z e ∨ SameRow Q z u ∨ SameRow Q z y ∨
        SameRow Q z m ∨ SameRow Q z x ∨ SameRow Q z v

theorem band_laws (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e) : BandLaws Q e o := by
  obtain ⟨i,j,c,d,n,h⟩ := six_counts w
  obtain ⟨_,_,_,_,ij,_⟩ := six_ranks w h
  obtain ⟨u,v,pair⟩ := sixth_pair w
  obtain ⟨m,em⟩ := (an_group w).reversible.onto e o
  obtain ⟨x,ux⟩ := (an_group w).reversible.onto u o
  obtain ⟨y,vy⟩ := (an_group w).reversible.onto v o
  exact ⟨grid_laws w pin,grid_size_laws w pin,band_sum_laws w pin,tensor_laws w pin,
    fun _ _ _ _ _ => rank_embed w,fun _ _ _ _ _ _ _ _ => rank_read_total w,
    fun _ _ _ _ _ _ _ _ _ _ => rank_read_lock w,
    fun _ root => ⟨sixth_norm w root,fun _ => weight_value_total w root,
      fun _ _ _ => weight_value_unique w root,fun _ _ _ _ left right =>
        ⟨fun _ _ => weight_value_sum w root left right,weight_value_inverse w root left right⟩⟩,
    fun _ _ => weight_negate w,fun _ _ _ => weight_tensor w,
    i,j,c,d,n,h,ij,fun _ => weight_descent w h,fun _ _ _ _ _ => weight_compensate w h,
    fun _ _ _ _ _ _ _ _ => band_parity w h,u,v,m,x,y,pair,em,ux,vy,
    sixth_distinct w h pair em ux vy,sixth_list w pair em ux vy⟩

theorem band_from_datum (h : Concise.ContactInput.datum Q) :
    ∃ e o i K L, Origin Q o ∧ Turn Q e o i ∧ hs_shared Q e K L ∧ BandLaws Q e o ∧
      hs_member K L (BandLaws Q e o) := by
  obtain ⟨e,K,L,sol,pin⟩ := hs_exact_criterion.mp h
  obtain ⟨o,_,_,_,_,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  obtain ⟨i,hi⟩ := turn_exists w
  have laws := band_laws w pin
  exact ⟨e,o,i,K,L,ra_origin w,hi,hs_at_pair sol pin,laws,(hs_member_rule sol _).mp laws⟩

theorem band_model :
    ∃ X : Type, ∃ Q : X → X → Prop, Concise.ContactInput.datum Q ∧
    ∃ e o i K L, Origin Q o ∧ Turn Q e o i ∧ hs_shared Q e K L ∧ BandLaws Q e o ∧
      hs_member K L (BandLaws Q e o) := by
  obtain ⟨X,Q,_,_,_,h,_⟩ := hs_response_exists
  exact ⟨X,Q,h,band_from_datum h⟩

#print axioms BandLaws
#print axioms band_laws
#print axioms band_from_datum
#print axioms band_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
