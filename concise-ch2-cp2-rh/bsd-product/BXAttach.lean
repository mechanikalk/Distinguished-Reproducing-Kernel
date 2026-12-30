import BXLocal

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d h k p u v x y z N T : X}

/-- At exponent zero both the power and the column entry are the unit.
    A positive exponent supplies a full block over the given cofactor. -/
theorem bx_attach (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (good : ¬ BQCritical Q e o p c)
    (read : BQCount Q e o p c N) (Nz : IntrinsicSum Q N z o)
    (pow : rpow_at Q e o p k d) (walk : BQRepeat Q e o p z k u h)
    (prev : BXProduct Q e o c a v) (pa : ¬ CountDvd Q e o p a)
    (da : am_mul Q e o d a x) (uv : am_mul Q e o u v y) : BXProduct Q e o c x y := by
  rcases bx_repeat_cases walk with ⟨ko,ue,_⟩|⟨_,_,_,hi,_,ik,_⟩
  · have de := (rpow_zero_iff w (cd_axis w hp.1) ko).mp pow
    exact bx_move w prev (am_congr w am_one_left da (am_rev de) am_refl)
      (am_congr w am_one_left uv (am_rev ue) am_refl)
  exact bx_push ⟨hp,roc_live w hi ik,pow,(bx_input w prev).1,pa,da⟩
    (.inr ⟨good,N,z,h,read,Nz,walk⟩) prev uv

/-- Advance the power and the column together while keeping the same
    cofactor. The bound on the new reading supplies its multiplication. -/
theorem bx_extend (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (good : ¬ BQCritical Q e o p c)
    (read : BQCount Q e o p c N) (Nz : IntrinsicSum Q N z o)
    (rz : Aligned Q e z) (terms : BQTerms Q e o p z T)
    (pow : rpow_at Q e o p k d) (walk : BQRepeat Q e o p z k u h)
    (prev : BXProduct Q e o c a v) (pa : ¬ CountDvd Q e o p a)
    (da : am_mul Q e o d a x) (px : am_mul Q e o p x b) :
    ∃ l s t g r, rpow_at Q e o p l s ∧ BQRepeat Q e o p z l t g ∧
      NormStep Q e o z p u h t g ∧ am_mul Q e o s a b ∧ am_mul Q e o t v r ∧
      BXProduct Q e o c b r := by
  have rp := cd_axis w hp.1
  obtain ⟨l,kl⟩ := (an_group w).reversible.toProbeSum.total k e
  obtain ⟨s,pd,_⟩ := am_total w rp d
  have ps := rpow_succ pow kl pd
  have sa := am_compose w pd da px
  obtain ⟨t,g,next⟩ := norm_step_total w rz rp u h
  have run : BQRepeat Q e o p z l t g :=
    fun S base step => step k l u h t g (walk S base step) kl next
  obtain ⟨_,_,box⟩ := terms.2.2.2.2.2 l t g run
  obtain ⟨r,tv,_⟩ := am_total w (bx_box_axis w box) v
  exact ⟨l,s,t,g,r,ps,run,next,sa,tv,bx_attach w hp good read Nz ps run prev pa sa tv⟩

#print axioms bx_attach
#print axioms bx_extend
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
