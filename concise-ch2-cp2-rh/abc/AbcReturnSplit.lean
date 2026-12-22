import AbcFanLaws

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

/-- Split the two divisibility tests into coprime factors with the same
    joint multiples. Restore each prime of the common factor on one side,
    keeping it off the other. The allocation need not be unique. -/
theorem abc_return_split (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (na : ¬ SameRow Q a o) (nb : ¬ SameRow Q b o) :
    ∃ u v t, rc_count Q e o u ∧ rc_count Q e o v ∧
      CountDvd Q e o u a ∧ CountDvd Q e o v b ∧ CountCoprime Q e o u v ∧
      am_mul Q e o u v t ∧ CountDvd Q e o a t ∧ CountDvd Q e o b t := by
  obtain ⟨g,x,y,gcd,ng,hx,nx,hy,gx,gy,cop,_⟩ := abc_residual_data w ha na hb
  have ny : ¬ SameRow Q y o := fun yo => nb ((am_zero w gy).mpr (.inr yo))
  let S := fun h => ∃ i j u v t, am_mul Q e o h x i ∧ am_mul Q e o h y j ∧
    rc_count Q e o u ∧ rc_count Q e o v ∧ (¬ SameRow Q u o) ∧ (¬ SameRow Q v o) ∧
    CountDvd Q e o u i ∧ CountDvd Q e o v j ∧ CountCoprime Q e o u v ∧
    am_mul Q e o u v t ∧ CountDvd Q e o i t ∧ CountDvd Q e o j t
  have build : S g := by
    refine count_prime_induction w gcd.1 ng S ?_ ?_
    · intro h he
      obtain ⟨t,_,xy⟩ := cd_mul w hx hy
      exact ⟨x,y,x,y,t,am_move w am_one_left (am_rev he) am_refl am_refl,
        am_move w am_one_left (am_rev he) am_refl am_refl,hx,hy,nx,ny,
        cd_self w hx,cd_self w hy,cop,xy,⟨y,hy,xy⟩,⟨x,hx,aq_comm w xy (cd_axis w hy)⟩⟩
    intro p h l hp hh _ ih ph
    obtain ⟨i,j,u,v,t,hi,hj,hu,hv,nu,nv,ui,vj,dis,uv,it,jt⟩ := ih
    have ci := count_mul w hh hx hi
    have cj := count_mul w hh hy hj
    obtain ⟨I,_,pi⟩ := cd_mul w hp.1 ci
    obtain ⟨J,_,pj⟩ := cd_mul w hp.1 cj
    obtain ⟨T,_,pt⟩ := cd_mul w hp.1 (count_mul w hu hv uv)
    have pp := cd_self w hp.1
    have iT := abc_dvd_product w pp it pi pt
    have jT := abc_dvd_product w pp jt pj pt
    have avoid : ∀ z, (¬ CountDvd Q e o p z) → CountCoprime Q e o z p := by
      rintro z miss d hd dz ⟨q,hq,dq⟩
      rcases hp.2.2.2 d q hd hq dq with de|qe
      · exact de
      have dp := am_congr w (am_one_right w (cd_axis w hd)) dq am_refl (am_rev qe)
      exact (miss (cd_move w dz dp am_refl)).elim
    rcases cd_decide w hp.1 hu with hit|miss
    · obtain ⟨U,hU,pu⟩ := cd_mul w hp.1 hu
      have vp := avoid v (fun pv => hp.2.2.1 (dis p hp.1 hit pv))
      have vu : CountCoprime Q e o v u := fun d hd dv du => dis d hd du dv
      have vU := abc_first_product_coprime w nv hp.1 hu vp vu pu
      exact ⟨I,J,U,v,T,am_compose w ph hi pi,am_compose w ph hj pj,
        hU,hv,aq_live w pu hp.2.1 nu,nv,abc_dvd_product w pp ui pu pi,
        cd_trans w vj ⟨p,hp.1,aq_comm w pj (cd_axis w cj)⟩,
        fun d hd dU dv => vU d hd dv dU,am_compose w pu uv pt,iT,jT⟩
    obtain ⟨V,hV,pv⟩ := cd_mul w hp.1 hv
    have Vu := am_compose w pv (aq_comm w uv (cd_axis w hv)) pt
    exact ⟨I,J,u,V,T,am_compose w ph hi pi,am_compose w ph hj pj,
      hu,hV,nu,aq_live w pv hp.2.1 nv,cd_trans w ui ⟨p,hp.1,aq_comm w pi (cd_axis w ci)⟩,
      abc_dvd_product w pp vj pv pj,abc_first_product_coprime w nu hp.1 hv (avoid u miss) dis pv,
      aq_comm w Vu (cd_axis w hu),iT,jT⟩
  obtain ⟨i,j,u,v,t,gi,gj,hu,hv,_,_,ui,vj,dis,uv,it,jt⟩ := build
  have ia := am_congr w gi gx am_refl am_refl
  have jb := am_congr w gj gy am_refl am_refl
  exact ⟨u,v,t,hu,hv,cd_move w ui am_refl ia,cd_move w vj am_refl jb,dis,uv,
    cd_move w it ia am_refl,cd_move w jt jb am_refl⟩

#print axioms abc_return_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
