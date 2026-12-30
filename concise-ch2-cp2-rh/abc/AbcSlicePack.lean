import AbcSliceSelect
import AbcSliceColumns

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

variable {C G H S D' U V W Y Z : X}

/-- With m=hD and v=sD+2l, the product of the column factors and
    the label, raised to m, is at most z^v. -/
theorem abc_slice_pack (w : rw_marked Q e o f M D P)
    (kl : IntrinsicSum Q k e l) (ll : IntrinsicSum Q l l i) (ih : IntrinsicSum Q i e h)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e C)
    (hD : rc_count Q e o D') (hDm : am_mul Q e o h D' m)
    (sD : am_mul Q e o s D' p) (pi' : IntrinsicSum Q p i v)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (hz : rc_count Q e o z) (rz : AbcRadical Q e o z G)
    (hit : AbcSliceEntry Q e o k l z G s a b j) :
    ∃ t x y u r g S U Z, AbcSlicePair Q e o z G d a b t x y ∧ rc_count Q e o t ∧
      Smaller Q e o t C ∧ AbcGroups Q e o m x u ∧ AbcGroups Q e o m y r ∧
      am_mul Q e o u r g ∧ am_mul Q e o j g S ∧ rc_count Q e o S ∧ (¬ SameRow Q S o) ∧
      rpow_at Q e o S m U ∧ rpow_at Q e o z v Z ∧ Within Q e o U Z := by
  obtain ⟨t,x,y,A,B,P',R,N,L,c,b',pair,ht,tC,hx,nx,hy,ny,xc,yc,hA,hB,rx,ry,AB,
    jP,Rh,zs,NL,hc,zl,cb⟩ := abc_slice_select w kl ll ih two three rz hit
  have hj := hit.1.1
  have hR := count_mul w hj (count_mul w hA hB AB) jP
  have hN := abc_power_count w hR Rh
  have hL := abc_power_count w hz zs
  obtain ⟨V,_,ND,_⟩ := rpow_total w (cd_axis w hN) hD
  obtain ⟨Y,_,LD,_⟩ := rpow_total w (cd_axis w hL) hD
  have Rm := abc_power_iterate w Rh ND hDm
  have zp := abc_power_iterate w zs LD sD
  have hV := abc_power_count w hN ND
  obtain ⟨H,hH,cc⟩ := cd_mul w hc hc
  obtain ⟨W,_,VH⟩ := cd_mul w hV hH
  obtain ⟨u,r,g,S,U,gu,gr,ur,jg,hS,nS,Sm,UW⟩ := abc_slice_columns w hm nm hx nx hy ny
    hc xc yc hA hB rx ry AB hj hit.1.2.1 jP cc Rm VH
  have hb := abc_power_count w hz zl
  obtain ⟨Q',hQ,bb⟩ := cd_mul w hb hb
  obtain ⟨Z,_,YQ⟩ := cd_mul w (abc_power_count w hL LD) hQ
  obtain ⟨e',he,_,ce⟩ := cb
  have le : Within Q e o c b' := ⟨e',he,ce⟩
  have WZ := abc_mul_mono w hV hQ (abc_power_mono w hN hL NL ND LD)
    (abc_mul_mono w hc hb le le cc bb) VH YQ
  exact ⟨t,x,y,u,r,g,S,U,Z,pair,ht,tC,gu,gr,ur,jg,hS,nS,Sm,
    rpow_add w zp (rpow_add w zl zl ll bb) pi' YQ,within_trans w UW WZ⟩

#print axioms abc_slice_pack
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
