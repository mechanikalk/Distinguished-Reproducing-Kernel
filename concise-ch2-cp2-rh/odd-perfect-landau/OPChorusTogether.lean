import OPChorusWindow

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f f' a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Renaming a unit cofactor leaves the same mark and input. -/
theorem op_chorus_together_unit (w : rw_marked Q e o f M D P)
    (read : OPNestRead Q e o d b p q) (qe : SameRow Q q e) :
    OPNestRead Q e o d b p e := by
  obtain ⟨hp,_,x,a,n,hx,bx,dx,xp,xx,ae,pq⟩ := read
  exact ⟨hp,count_one w,x,a,n,hx,bx,dx,xp,xx,ae,am_move w pq am_refl qe am_refl⟩

/-- A simultaneous hit reads one row at both coprime cofactors.
    That row must be the unit. Conversely unit readings at both
    marks force the original cofactors to agree with the unit,
    where the batch exists and both squares divide its product. -/
theorem op_chorus_together {L : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d)
    (pq : OPNestRead Q e o d b p q) (ri : OPNestRead Q e o d b r i)
    (cop : CountCoprime Q e o q i)
    (hq : OPResidueBand Q e o L q) (hi : OPResidueBand Q e o L i)
    (hz : rc_count Q e o z) (hk : rc_count Q e o k)
    (_pp : am_mul Q e o p p a) (_rr : am_mul Q e o r r c)
    (first : ∀ t s F W, rc_count Q e o t → Within Q e o t L → am_mul Q e o z t s →
      IntrinsicSum Q s d F → OPBatch Q e o F o k W → (CountDvd Q e o a W ↔ SameRow Q t q))
    (second : ∀ t s F W, rc_count Q e o t → Within Q e o t L → am_mul Q e o z t s →
      IntrinsicSum Q s d F → OPBatch Q e o F o k W → (CountDvd Q e o c W ↔ SameRow Q t i)) :
    (∃ t s F W, rc_count Q e o t ∧ Within Q e o t L ∧ am_mul Q e o z t s ∧
      IntrinsicSum Q s d F ∧ OPBatch Q e o F o k W ∧ CountDvd Q e o a W ∧ CountDvd Q e o c W) ↔
      OPNestRead Q e o d b p e ∧ OPNestRead Q e o d b r e := by
  constructor
  · rintro ⟨t,s,F,W,ht,tl,zt,sd,batch,aw,cw⟩
    have tq := (first t s F W ht tl zt sd batch).mp aw
    have ti := (second t s F W ht tl zt sd batch).mp cw
    have te := cop t ht (cd_move w (cd_self w hq.1) (am_rev tq) am_refl)
      (cd_move w (cd_self w hi.1) (am_rev ti) am_refl)
    exact ⟨op_chorus_together_unit w pq (am_trans (am_rev tq) te),
      op_chorus_together_unit w ri (am_trans (am_rev ti) te)⟩
  rintro ⟨pe,re⟩
  have one := count_one w
  have el := within_trans w (divisor_within w one hq.2.1 ⟨q,hq.1,am_one_left⟩) hq.2.2
  have ze := am_one_right w (cd_axis w hz)
  obtain ⟨F,zd⟩ := (an_group w).reversible.toProbeSum.total z d
  obtain ⟨W,batch⟩ := op_batch_exists w (count_add w hz (rc_succ one two) zd) (rc_null am_refl) hk
  exact ⟨e,z,F,W,one,el,ze,zd,batch,
    (first e z F W one el ze zd batch).mpr (op_nest_same w two am_refl pe pq),
    (second e z F W one el ze zd batch).mpr (op_nest_same w two am_refl re ri)⟩

#print axioms op_chorus_together_unit
#print axioms op_chorus_together
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
