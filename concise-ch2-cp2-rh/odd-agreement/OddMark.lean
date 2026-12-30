import RHPrime
import RHPrimeRoot

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {e o f i : X}

/-- The mark two is the product of one plus the turn and its adjoint.
    Each factor is a nonunit. Its own norm four still admits a nonzero
    shifted parameter solving the one-step equation. -/
theorem odd_mark (w : rw_marked Q e o f M D₀ P) (hi : Turn Q e o i) :
    ∃ q n s c z d, IntrinsicSum Q e e q ∧ IntrinsicSum Q q q n ∧
      Gaussian Q e o i q ∧ (¬ SameRow Q q o) ∧ (¬ LatticeUnit Q e o i q) ∧
      (¬ PrimeEquation Q e o i q) ∧ NormAt Q e o q n ∧ Aligned Q e n ∧
      Aligned Q e s ∧ Casimir Q e o s c ∧ IntrinsicSum Q c e z ∧
      Aligned Q e z ∧ (¬ SameRow Q z o) ∧ IntrinsicSum Q e z d ∧
      IntrinsicSum Q n d o := by
  obtain ⟨p,q,_,two,⟨v,pv,m⟩,atom⟩ := first_atom w hi
  have hv := gaussian_star w hi atom.1 pv
  have vq : NormAt Q e o v q := ⟨p,am_star_rev w pv,aq_comm w m (gaussian_axis w hv)⟩
  have va := norm_two_atom w hi hv two vq
  have composite : ¬ PrimeEquation Q e o i q := by
    intro prime
    have split := ((prime_iff_atom w hi).mp prime).2.2.2 p v atom.1 hv m
    exact split.elim atom.2.2.1 va.2.2.1
  have hq := gaussian_mul w hi atom.1 hv m
  have nq := roc_live w (count_one w) two
  have cq := rc_succ (count_one w) two
  have qq := rc_self w cq
  obtain ⟨n,qn,_⟩ := am_total w (gaussian_axis w hq) q
  have four := ad_right w (an_group w) two am_one_left am_one_left qn
  have norm : NormAt Q e o q n := ⟨q,qq,qn⟩
  have nu : ¬ LatticeUnit Q e o i q := by
    intro unit
    have ne := norm_unique w norm (unit_norm w hi unit)
    have qe := (factor_one w cq cq (am_move w qn am_refl am_refl ne)).1
    have zero := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
    exact am_one_live w (rc_injective w two zero qe)
  obtain ⟨r,_,_,_,qr,_⟩ := am_inverse w (gaussian_axis w hq) nq
  obtain ⟨s,c,z,d,_,cas,shift,ez,_,_,nd⟩ := prime_root w qq qr norm
  have rn := an_sum_axis w (gaussian_axis w hq) (gaussian_axis w hq) four
  have rz := az_diff_axis w am_unit (az_diff_axis w rn (am_null w) nd) ez
  have nz : ¬ SameRow Q z o := by
    intro zo
    have ed := (rc_add_zero w zo).mp ez
    have ne := (ag_rows w am_refl (am_rev ed) am_refl).mp nd
    exact roc_live w (count_mul w cq cq qn) ne am_refl
  obtain ⟨t,a,b,u,st,prod,neg,twice,last⟩ := cas
  exact ⟨q,n,s,c,z,d,two,four,hq,nq,nu,composite,norm,rn,ad_axis w prod,
    ⟨t,a,b,u,st,prod,neg,twice,last⟩,shift,rz,nz,ez,nd⟩

#print axioms odd_mark
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
