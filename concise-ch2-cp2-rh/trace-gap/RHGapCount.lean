import RHResidualReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}
variable {A B C E F G H I J U V W Y Z : X}

/-- The scale of a reading edge is a positive count. Its predecessor
    provides the nonnegative difference n−1 needed at later steps. -/
theorem gap_count (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (edge : ReadingEdge Q e o S K L q s n) :
    ro_positive Q e o n ∧ (∃ a, ro_real_square Q e o a ∧ IntrinsicSum Q a e n) ∧
    ∃ p, PrimeEquation Q e o i p ∧ am_mul Q e o p q s ∧ NormAt Q e o p n := by
  obtain ⟨pos,x,y,a,b,qx,sy,xx,yy,nb⟩ := residual_edge w hi eq k' l' edge
  obtain ⟨_,_,⟨sq,cover,_⟩,_⟩ := edge
  have nq : ¬ SameRow Q q o := fun h => am_one_live w ((am_zero w qx).mpr (.inl h))
  obtain ⟨p,hp,pq⟩ := (residual_prime_iff w hi eq ((eq q).mp sq) nq).mp cover
  obtain ⟨m,pn,cm⟩ := gaussian_norm w hi hp.1
  obtain ⟨u,py,_⟩ := am_total w (ad_axis w pq) y
  obtain ⟨_,qu,_⟩ := am_total w (ad_axis w qx) u
  have eq' := am_assoc w (aq_comm w pq (ad_axis w qx)) py sy qu
  have ux := (am_cancel w nq qu qx).mpr (am_rev eq')
  obtain ⟨_,⟨X',sx,xX⟩⟩ := scalar_norm w (ad_axis w (am_reverse w qx))
  obtain ⟨_,⟨Y',ty,yY⟩⟩ := scalar_norm w (ad_axis w (am_reverse w sy))
  have xa : NormAt Q e o x a := ⟨X',sx,am_move w xX am_refl am_refl
    (ap_unique w (norm_pair_axis w ⟨X',sx,xX⟩) xx)⟩
  have yb : NormAt Q e o y b := ⟨Y',ty,am_move w yY am_refl am_refl
    (ap_unique w (norm_pair_axis w ⟨Y',ty,yY⟩) yy)⟩
  have mb := norm_mul w pn yb (am_move w py am_refl am_refl ux) xa
  have live : ¬ SameRow Q b o := fun h =>
    am_one_live w ((am_zero w sy).mpr (.inr ((norm_zero w yb).mp h)))
  have mn := (am_cancel w live (aq_comm w mb yy.1) (aq_comm w nb yy.1)).mpr am_refl
  obtain ⟨j,cj,je⟩ := (rc_cases (count_move w cm mn)).resolve_left pos.2
  obtain ⟨t,pt,mt⟩ := pn
  exact ⟨pos,⟨j,roc_nonnegative w cj,je⟩,p,hp,pq,t,pt,am_move w mt am_refl am_refl mn⟩

#print axioms gap_count
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
