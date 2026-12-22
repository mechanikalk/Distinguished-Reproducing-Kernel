import AbcBandRoom
import AbcBandCube
import AbcBandDegree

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

variable {A B U V : X}

/-- An explicit comparison of the two differences. The four factors
    of y are all bounded by the fourth power of the larger root. -/
def AbcBandFactors (Q : X → X → Prop) (e o y j : X) : Prop :=
  ∃ b l s t g h, rc_count Q e o b ∧ rc_count Q e o l ∧ rc_count Q e o s ∧
    rc_count Q e o t ∧ am_mul Q e o b l g ∧ am_mul Q e o s t h ∧ am_mul Q e o g h y ∧
    Within Q e o b j ∧ Within Q e o l j ∧ Within Q e o s j ∧ Within Q e o t j

theorem abc_band_factors (w : rw_marked Q e o f M D P)
    (deg : AbcBandDegree Q e d) (ha : rc_count Q e o a) (hc : rc_count Q e o c)
    (na : ¬ SameRow Q a o) (ac : Smaller Q e o a c)
    (aA : rpow_at Q e o a d A) (cB : rpow_at Q e o c d B)
    (add : IntrinsicSum Q A y B) :
    ∃ j k, rc_count Q e o j ∧ am_mul Q e o j j k ∧ am_mul Q e o j k B ∧
      Within Q e o a j ∧ Within Q e o c j ∧ AbcBandFactors Q e o y j := by
  obtain ⟨x,hx,aa⟩ := cd_mul w ha ha
  obtain ⟨z,hz,cc⟩ := cd_mul w hc hc
  obtain ⟨u,hu,ax⟩ := cd_mul w ha hx
  obtain ⟨v,hv,cz⟩ := cd_mul w hc hz
  obtain ⟨i,_,xx⟩ := cd_mul w hx hx
  obtain ⟨j,hj,zz⟩ := cd_mul w hz hz
  obtain ⟨s,sum⟩ := (an_group w).reversible.toProbeSum.total x z
  obtain ⟨l,uv⟩ := (an_group w).reversible.toProbeSum.total u v
  have le : Within Q e o a c := by
    obtain ⟨r,hr,_,ar⟩ := ac
    exact ⟨r,hr,ar⟩
  have xz := abc_mul_mono w ha hc le le aa cc
  obtain ⟨b,hb,diff⟩ := abc_mul_mono w ha hz le xz ax cz
  obtain ⟨bl,ac'⟩ := abc_band_squeeze w ha ac aa ax uv diff
  obtain ⟨sj,lj,cj⟩ := abc_band_room w ha hc na ac aa cc ax cz zz sum uv
  obtain ⟨t,h,g,R,ht,hh,_,xh,tg,st,U,V,uu,vv,UV⟩ :=
    abc_band_cube w ha hc aa cc ax cz xx zz sum ac'
  obtain ⟨UU,_⟩ := abc_band_powers w deg ha aa ax xx uu aA
  obtain ⟨VV,k,jj,jk⟩ := abc_band_powers w deg hc cc cz zz vv cB
  have hl := count_add w hu hv uv
  obtain ⟨f₁,hf,prod⟩ := cd_mul w hb hl
  have hU := count_mul w hu hu uu
  have hV := count_mul w hv hv vv
  have mid := abc_square_difference w hu hv diff uv uu vv prod
  obtain ⟨f₂,_,last⟩ := cd_mul w hf (count_add w hU hV UV)
  have out := abc_square_difference w hU hV mid UV UU VV last
  have fy := (an_group w).cancel out add am_refl
  exact ⟨j,k,hj,jj,jk,within_trans w le cj,cj,b,l,s,t,f₁,R,hb,hl,count_add w hx hz sum,ht,
    prod,st,am_move w last am_refl am_refl fy,within_trans w bl lj,lj,sj,
    ⟨g,count_mul w hx hh xh,tg⟩⟩

#print axioms AbcBandFactors
#print axioms abc_band_factors
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
