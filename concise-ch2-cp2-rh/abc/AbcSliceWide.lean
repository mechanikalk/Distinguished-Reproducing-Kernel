import AbcSliceReserve
import AbcSliceFactor

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b d j k l m p v z f' a' D' N G A' : X}

/-- When z ≤ rad(z)^N the same bound holds with rad(c) as base.
    For D' = 4N+2 this gives a bound two powers below z^(kD')
    for the two columns together with their label. -/
theorem abc_slice_wide (w : rw_marked Q e o f M D P)
    (kl : IntrinsicSum Q k e l) (two : IntrinsicSum Q e e d)
    (four : IntrinsicSum Q d d f') (Nf : am_mul Q e o N f' a')
    (ad : IntrinsicSum Q a' d D') (lD : am_mul Q e o l D' m)
    (kD : am_mul Q e o k D' p) (vd : IntrinsicSum Q v d p)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) (hv : rc_count Q e o v)
    (rz : AbcRadical Q e o z G) (GN : rpow_at Q e o G N A') (zA : Within Q e o z A')
    (hit : AbcOutputSlice Q e o k l z a b j) :
    ∃ i t s S U Z, AbcGroups Q e o m a i ∧ AbcGroups Q e o m b t ∧
      am_mul Q e o i t s ∧ am_mul Q e o j s S ∧ rc_count Q e o S ∧ (¬ SameRow Q S o) ∧
      rpow_at Q e o S m U ∧ rpow_at Q e o z v Z ∧ Within Q e o U Z := by
  obtain ⟨hj,nj,c,n,r,J,u,bv,point,⟨hz,E,rc,Ez⟩,jr,jl,ck,ex⟩ := hit
  obtain ⟨hc,nc,_⟩ := abc_positive w point
  have nE : ¬ SameRow Q E o := fun eo => nc ((am_zero w Ez).mpr (.inl eo))
  have nz : ¬ SameRow Q z o := fun zo => nc ((am_zero w Ez).mpr (.inr zo))
  obtain ⟨F,hF,_,GF,_⟩ := abc_slice_factor w hc nc hz rc Ez rz
  have GE := divisor_within w rz.1 nE ⟨F,hF,GF⟩
  obtain ⟨C,EN,_⟩ := abc_power w rc.1 nE (rpow_count GN)
  have zC := within_trans w zA (abc_power_mono w rz.1 rc.1 GE GN EN)
  have ha := point.1
  have hb := point.2.1
  have na := point.2.2.1
  have nb := point.2.2.2.1
  obtain ⟨A,ra⟩ := abc_radical_exists w ha na
  obtain ⟨B,rb⟩ := abc_radical_exists w hb nb
  obtain ⟨T,AB,TE⟩ := abc_split_radical w point ra rb rc
  have hT := count_mul w ra.1 rb.1 AB
  have nT : ¬ SameRow Q T o := fun To =>
    (abc_positive w point).2.2.2.2.2.1 ((am_zero w TE).mpr (.inl To))
  obtain ⟨R,hR,jT⟩ := cd_mul w hj hT
  have nR := aq_live w jT nj nT
  obtain ⟨x,Rl,hx,_⟩ := abc_power w hR nR (rpow_count jl)
  obtain ⟨y,zk,_⟩ := abc_power w hz nz (rpow_count ck)
  obtain ⟨g,_,xE⟩ := cd_mul w hx rc.1
  have gy := (abc_output_cancel w hR rc.1 nE hz (am_compose w jT TE jr) Ez kl jl ck Rl zk xE).mp ex
  obtain ⟨L,hL,Lm⟩ := (rc_cases hm).resolve_left nm
  obtain ⟨i,_,gi,ci⟩ := abc_group_cost w ha na hL Lm ra
  obtain ⟨t,_,gt,ct⟩ := abc_group_cost w hb nb hL Lm rb
  obtain ⟨s,hs,it⟩ := cd_mul w ci.1 ct.1
  obtain ⟨S,hS,js⟩ := cd_mul w hj hs
  obtain ⟨q,_,ab⟩ := cd_mul w ha hb
  obtain ⟨H,hH,cc⟩ := cd_mul w hc hc
  obtain ⟨U,_,Sm,_⟩ := rpow_total w (cd_axis w hS) hm
  obtain ⟨V,Rm,hV,_⟩ := abc_power w hR nR hm
  obtain ⟨W,_,VH⟩ := cd_mul w hV hH
  have UW := abc_output_cost w point hT nT ab (abc_join_cost w ab AB it ci ct) hj nj jT js cc Sm Rm VH
  obtain ⟨Z,zv,_⟩ := abc_power w hz nz hv
  have WZ := abc_slice_reserve w hR rc.1 nE hz nz Ez Rl zk xE gy two four EN zC
    Nf ad lD kD vd cc Rm VH zv
  exact ⟨i,t,s,S,U,Z,gi,gt,it,js,hS,aq_live w js nj (aq_live w it ci.2.1 ct.2.1),Sm,zv,
    within_trans w UW WZ⟩

#print axioms abc_slice_wide
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
