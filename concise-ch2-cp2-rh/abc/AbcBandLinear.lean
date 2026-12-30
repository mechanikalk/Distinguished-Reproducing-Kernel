import AbcBandLimit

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

variable {R U V : X}

/-- Multiplying a linear failure by the preceding power pays for
    the degree in the upper bound for the new radical. -/
theorem abc_band_scale (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (kd : am_mul Q e o k d i)
    (point : AbcPoint Q e o a b c n r)
    (ir : am_mul Q e o i r j) (jc : Smaller Q e o j c)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (data : AbcFoldPower Q e o a b c n r d x y z l s)
    (ks : am_mul Q e o k s u) : Smaller Q e o u z := by
  obtain ⟨hc,nc,_,_,hr,_⟩ := abc_positive w point
  obtain ⟨_,cz,last,_,_,size⟩ := data
  obtain ⟨hz,_,_,_,hs,_⟩ := abc_positive w last
  obtain ⟨t,ht,td⟩ := (rc_cases hd).resolve_left nd
  obtain ⟨v,cv,hv,nv,_⟩ := abc_power w hc nc ht
  obtain ⟨R,hR,rv⟩ := cd_mul w hr hv
  obtain ⟨U,hU,dR⟩ := cd_mul w hd hR
  obtain ⟨V,_,kU⟩ := cd_mul w hk hU
  have jv := am_compose w ir rv (am_compose w kd dR kU)
  have hj := count_mul w (count_mul w hk hd kd) hr ir
  have Vz := (abc_dilate w hj hc hv nv (aq_comm w jv (cd_axis w hv))
    (aq_comm w ((rpow_step w cv td).mp cz) (cd_axis w hv))).mp jc
  have uV := abc_mul_mono w hk hU (abc_within_self w k) (size t v R U ht td cv rv dR) ks kU
  exact abc_smooth_above w (count_mul w hk hs ks) hz uV Vz

/-- The cube restriction cannot give a fixed linear constant.
    Even the first summand can be kept at the unit row. -/
theorem abc_band_linear (w : rw_marked Q e o f M D P) (hk : rc_count Q e o k) :
    ∃ x y z l s m u, AbcPoint Q e o x y z l s ∧ SameRow Q x e ∧
      AbcBand Q e o m z l ∧ AbcBandFactors Q e o y m ∧
      am_mul Q e o k s u ∧ Smaller Q e o u z := by
  obtain ⟨d,deg,hd,nd⟩ := abc_band_degree w
  obtain ⟨i,hi,kd⟩ := cd_mul w hk hd
  obtain ⟨b,c,n,r,j,point,ir,jc⟩ := abc_linear_fails w hi
  obtain ⟨x,y,z,l,s,data⟩ := abc_fold_power w point hd nd
  have out := data.2.2.1
  obtain ⟨u,_,ks⟩ := cd_mul w hk (abc_positive w out).2.2.2.2.1
  have uz := abc_band_scale w hk kd point ir jc hd nd data ks
  have ed : rpow_at Q e o e d e :=
    hd (fun i => rpow_at Q e o e i e)
      (fun _ io => rpow_null am_unit io am_refl)
      (fun _ _ prev step => rpow_succ prev step am_one_left)
  have xe := rpow_congr w data.1 ed am_refl am_refl
  obtain ⟨m,band,fac⟩ := abc_band_roots w deg point data.1 data.2.1 out
  exact ⟨x,y,z,l,s,m,u,out,xe,band,fac,ks,uz⟩

#print axioms abc_band_scale
#print axioms abc_band_linear
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
