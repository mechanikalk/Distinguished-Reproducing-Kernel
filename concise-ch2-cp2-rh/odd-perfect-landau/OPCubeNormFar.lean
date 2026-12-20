import OPCubeNorm

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Above any bound take an even power of two r and the base a = r³.
    The power a^r is a multiple of r and a cube with root r^r, so
    its norm is composite even at this arbitrarily large index. -/
theorem op_cube_norm_far (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hm : rc_count Q e o m) :
    ∃ k r h a x u b, rpow_at Q e o d k r ∧ Smaller Q e o m r ∧
      rc_count Q e o a ∧ rpow_at Q e o a r x ∧ rc_count Q e o x ∧
      (¬ SameRow Q x o) ∧ CountDvd Q e o d x ∧ CountDvd Q e o r x ∧
      CountDvd Q e o d r ∧ am_mul Q e o r r h ∧ am_mul Q e o r h a ∧
      Smaller Q e o m x ∧ am_mul Q e o x x u ∧ IntrinsicSum Q u e b ∧
      ¬ CountPrime Q e o b := by
  obtain ⟨k,r,pow,hr,nr,dr,mr⟩ := op_cube_norm_index w two hm
  obtain ⟨i,hi,ir⟩ := (rc_cases hr).resolve_left nr
  obtain ⟨z,_,prev,_⟩ := rpow_total w (cd_axis w hr) hi
  have hz := op_period_power_count w hr prev
  have nz : ¬ SameRow Q z o := by
    refine rpow_induct prev (fun _ v => ¬ SameRow Q v o) ?_ ?_
    · exact fun _ _ _ ve vo => am_one_live w (am_trans (am_rev ve) vo)
    exact fun _ _ _ _ _ live _ prod => aq_live w prod nr live
  obtain ⟨y,hy,rz⟩ := cd_mul w hr hz
  have ny := aq_live w rz nr nz
  have ry : CountDvd Q e o r y := ⟨z,hz,rz⟩
  have ye : ¬ SameRow Q y e := by
    intro same
    obtain ⟨j,hj,dj⟩ := cd_move w (cd_trans w dr ry) am_refl same
    exact am_one_live w (rc_injective w two
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
      (factor_one w (rc_succ (count_one w) two) hj dj).1)
  obtain ⟨h,hh,rr⟩ := cd_mul w hr hr
  obtain ⟨a,ha,rh⟩ := cd_mul w hr hh
  obtain ⟨t,ht,yy⟩ := cd_mul w hy hy
  obtain ⟨x,hx,yt⟩ := cd_mul w hy ht
  have root := rpow_succ prev ir rz
  have square := (rpow_product w rr root root).mpr yy
  have cube := (rpow_product w rh root square).mpr yt
  have nx := aq_live w yt ny (aq_live w yy ny ny)
  have rx := cd_trans w ry (show CountDvd Q e o y x from ⟨t,ht,yt⟩)
  have mx := (op_bound w hx hm).resolve_left
    (fun xm => read_no_back w mr (within_trans w (divisor_within w hr nx rx) xm))
  obtain ⟨u,_,xx⟩ := cd_mul w hx hx
  obtain ⟨b,ue⟩ := (an_group w).reversible.toProbeSum.total u e
  exact ⟨k,r,h,a,x,u,b,pow,mr,ha,cube,hx,nx,cd_trans w dr rx,rx,dr,rr,rh,mx,xx,ue,
    op_cube_norm w hy ny ye yy yt xx ue⟩

#print axioms op_cube_norm_far
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
