import AbcSlopeKey
import AbcSlopeList
import AbcSlopeCross
import AbcSlopePowerCross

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

/-- If two keys agree, AJ ≤ z. Multiplication by xy gives
    aj ≤ xyz for the actual summands. -/
theorem abc_slope_key_cross (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y) (hz : rc_count Q e o z)
    (xy : am_mul Q e o x y p) (pz : am_mul Q e o p z q)
    (kl : IntrinsicSum Q k e l)
    (first : AbcSlopeKey Q e o k l x y z a b g)
    (second : AbcSlopeKey Q e o k l x y z i j h)
    (same : SameRow Q g h) (aj : am_mul Q e o a j u) : Within Q e o u q := by
  obtain ⟨A,_,_,_,_,_,hA,_,Ax,_,_,Al,_,_,_,ez,one⟩ := first
  obtain ⟨I,J,_,_,_,_,hI,hJ,_,Jy,IJ,Il,Tl,zk,ex,_,two⟩ := second
  obtain ⟨t,_,AJ⟩ := cd_mul w hA hJ
  have tz := abc_slope_power_cross w hz ez hA hI hJ kl Al Il one two same IJ Tl zk ex AJ
  have hp := count_mul w hx hy xy
  have pt := aq_comm w (aq_quad w Ax Jy AJ xy aj) (cd_axis w hp)
  exact abc_mul_mono w hp hz (abc_within_self w p) tz pt pz

theorem abc_slope_key_decode (w : rw_marked Q e o f M D P)
    (kl : IntrinsicSum Q k e l)
    (left : AbcSlopeException Q e o k l x y z a b c)
    (right : AbcSlopeException Q e o k l x y z i j d)
    (first : AbcSlopeKey Q e o k l x y z a b g)
    (second : AbcSlopeKey Q e o k l x y z i j h)
    (same : SameRow Q g h) : SameRow Q a i ∧ SameRow Q b j ∧ SameRow Q c d := by
  obtain ⟨_,_,_,_,one,ax,bY,cz,_⟩ := left
  obtain ⟨_,_,_,_,two,ix,jY,dz,_⟩ := right
  obtain ⟨p,hp,xy⟩ := cd_mul w ax.1 bY.1
  obtain ⟨q,_,pz⟩ := cd_mul w hp cz.1
  obtain ⟨u,_,aj⟩ := cd_mul w one.1 two.2.1
  obtain ⟨v,_,ib⟩ := cd_mul w two.1 one.2.1
  exact abc_slope_cross_bound w one two ax.1 bY.1 cz.1
    (abc_repeat_leg_dvd w ax) (abc_repeat_leg_dvd w bY) (abc_repeat_leg_dvd w cz)
    (abc_repeat_leg_dvd w ix) (abc_repeat_leg_dvd w jY) (abc_repeat_leg_dvd w dz)
    xy pz aj (aq_comm w ib (cd_axis w one.2.1))
    (abc_slope_key_cross w ax.1 bY.1 cz.1 xy pz kl first second same aj)
    (abc_slope_key_cross w ax.1 bY.1 cz.1 xy pz kl second first (am_rev same) ib)

/-- At most k exceptional ordered sums in each class, over all
    heights. The bound is independent of all three remaining factors. -/
theorem abc_slope_exceptions (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (kl : IntrinsicSum Q k e l) :
    AbcAtMost Q e o k (AbcSlopeException Q e o k l x y z) := by
  refine abc_slope_list w (R := fun a b _ g => AbcSlopeKey Q e o k l x y z a b g)
    hk (fun _ _ _ hit => abc_slope_key w kl hit) ?_
  intro a b c i j d g h left right _ first second same
  exact abc_slope_key_decode w kl left right first second same

#print axioms abc_slope_key_cross
#print axioms abc_slope_key_decode
#print axioms abc_slope_exceptions
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
