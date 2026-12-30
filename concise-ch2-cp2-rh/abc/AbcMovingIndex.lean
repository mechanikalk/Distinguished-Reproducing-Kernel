import AbcHighLift
import AbcFreshLaws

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

variable {Y W : X}

/-- Exponent order matters. One fixed sum with height above twice
    its radical supplies at least Y high labels at index 2Y. -/
def AbcMovingIndex (Q : X → X → Prop) (e o : X) : Prop :=
  ∃ b c n r, AbcPoint Q e o e b c n r ∧
    ∀ Y, rc_count Q e o Y → Within Q e o c Y →
      ∃ k, IntrinsicSum Q Y Y k ∧ rc_count Q e o k ∧ (¬ SameRow Q k o) ∧
        ∀ h v, rc_count Q e o h → rc_count Q e o v → Smaller Q e o v h →
          (∀ i, rc_count Q e o i → Smaller Q e o i Y →
            ∃ j, IntrinsicSum Q Y i j ∧ AbcHigh Q e o h v k Y e b j) ∧
          ∀ W, AbcAtMost Q e o W (AbcHigh Q e o h v k Y) → Within Q e o Y W

theorem abc_moving_index (w : rw_marked Q e o f M D P) : AbcMovingIndex Q e o := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨d,two⟩ := plus e e
  have pd := abc_leg_two_prime w two
  obtain ⟨b,c,n,r,f',point,dr,fc⟩ := abc_linear_fails w pd.1
  obtain ⟨hc,nc,_,_,hr,nr,_⟩ := abc_positive w point
  have hf := count_mul w pd.1 hr dr
  have nf := aq_live w dr pd.2.1 nr
  refine ⟨b,c,n,r,point,?_⟩
  intro Y hY cY
  have ec : Smaller Q e o e c := ⟨b,point.2.1,point.2.2.2.1,point.2.2.2.2.2.1⟩
  have eY := (abc_order w hY (count_one w)).resolve_left
    (fun Ye => read_no_back w ec (within_trans w cY Ye))
  have nY := abc_digits_base_live w eY
  obtain ⟨k,yy⟩ := plus Y Y
  have hk := count_add w hY hY yy
  have nk := abc_add_live w hY hY nY yy
  obtain ⟨x,ck,hx,_⟩ := abc_power w hc nc hk
  obtain ⟨y,rk,hy,_⟩ := abc_power w hr nr hk
  obtain ⟨p,dp,hp,_⟩ := abc_power w pd.1 pd.2.1 hk
  obtain ⟨q,_,py⟩ := cd_mul w hp hy
  have qx := abc_power_strict w hf nf hc nc fc nk ((rpow_product w dr dp rk).mpr py) ck
  have kp := abc_prime_power_high w pd hk dp
  refine ⟨k,yy,hk,nk,?_⟩
  intro h v hh hv vh
  obtain ⟨s,ys,hs,_⟩ := abc_power w hY nY hv
  obtain ⟨t,yt,_,_⟩ := abc_power w hY nY hh
  have st := (abc_index_strict w hY eY ys yt).mp vh
  have all : ∀ i, rc_count Q e o i → Smaller Q e o i Y →
      ∃ j, IntrinsicSum Q Y i j ∧ AbcHigh Q e o h v k Y e b j := by
    rintro i hi ⟨g,hg,_,ig⟩
    obtain ⟨j,yi⟩ := plus Y i
    have hj := count_add w hY hi yi
    have nj := abc_add_live w hY hi nY yi
    have jk : Within Q e o j k :=
      ⟨g,hg,an_swap w (az_rotate w (an_swap w ig) (an_swap w yi) yy)⟩
    obtain ⟨z,hz,jy⟩ := cd_mul w hj hy
    have zq := abc_mul_mono w hj hy (within_trans w jk kp) (abc_within_self w y) jy py
    have zx := (abc_order w hx hz).resolve_left (fun xz => read_no_back w qx (within_trans w xz zq))
    obtain ⟨u,ju,hu,_⟩ := abc_power w hj nj hh
    have tu := abc_power_mono w hY hj ⟨i,hi,yi⟩ yt ju
    have su := (abc_order w hu hs).resolve_left (fun us => read_no_back w st (within_trans w tu us))
    exact ⟨j,yi,⟨hj,nj,c,n,r,x,y,z,point,cY,ck,rk,jy,zx⟩,u,s,ju,ys,su⟩
  refine ⟨all,?_⟩
  intro W cap
  refine cap Y (fun i _ _ j => IntrinsicSum Q Y i j) hY ?_ ?_
  · intro i hi iy
    obtain ⟨j,yi,hit⟩ := all i hi iy
    exact ⟨e,b,j,yi,hit⟩
  exact fun _ _ _ _ _ _ _ _ yi yj _ _ ij => (an_group w).cancel yi yj ij

#print axioms AbcMovingIndex
#print axioms abc_moving_index
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
