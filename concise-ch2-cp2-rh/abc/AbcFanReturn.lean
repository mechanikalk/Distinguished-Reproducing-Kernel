import AbcFanTest
import AbcFanIndex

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

variable {F H K Z : X}

/-- Pick the first power beyond the bound. The same positive
    index can still accommodate K times that power. -/
theorem abc_fan_omit (w : rw_marked Q e o f M D P)
    (few : AbcFanSparse Q e o) : AbcFanOmit Q e o := by
  intro K hK nK
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨d,two⟩ := plus e e
  have pd := abc_leg_two_prime w two
  obtain ⟨F,_,four⟩ := cd_mul w pd.1 pd.1
  obtain ⟨b,kk⟩ := plus K K
  have hb := count_add w hK hK kk
  have nb := abc_add_live w hK hK nK kk
  obtain ⟨B,bb⟩ := plus b b
  obtain ⟨j,W,H,hj,nj,hW,nW,BW,Hj,all⟩ := few B (count_add w hb hb bb)
    (abc_add_live w hb hb nb bb)
  obtain ⟨i,ji⟩ := plus j e
  obtain ⟨t,p,T,dt,Wp,pb,Ti⟩ := abc_fan_index w two hK kk bb hW ji BW Hj (.inr nW)
  obtain ⟨Z,hZ,nZ,thin⟩ := all d F t p two four dt Wp
  have hp := abc_power_count w pd.1 dt
  have np := abc_power_live w pd.1 pd.2.1 dt
  obtain ⟨U,_,pK⟩ := cd_mul w hp hK
  have UT := abc_mul_mono w hp hb (abc_within_self w p) ⟨K,hK,kk⟩ pK pb
  refine ⟨d,F,t,p,j,i,U,Z,two,four,dt,hj,nj,ji,pK,within_trans w UT Ti,hZ,nZ,?_⟩
  intro l m u v x hu Zu win first full
  have bound := thin l m u v x hu Zu win first
  obtain ⟨r,_,hr,nr,_,_,pr,pl,_⟩ := win
  exact read_no_back w Wp (abc_fan_lower w hp (count_mul w hp hr pr) (aq_live w pr np nr)
    pl hu full bound)

/-- Recover the actual first input for a forced window. Every
    positive input that passes the prefix has the full reading. -/
theorem abc_fan_input (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (four : am_mul Q e o d d F)
    (dt : rpow_at Q e o d t p) (hj : rc_count Q e o j)
    (family : AbcFanFamily Q e o d F p j c) :
    ∃ l m u v x, rc_count Q e o u ∧ Within Q e o c u ∧
      AbcFanWindow Q e o F p l m u v ∧ AbcFirstInput Q e o j v x ∧
      AbcFanFull Q e o l m u v x ∧
      ∀ y, rc_count Q e o y → (¬ SameRow Q y o) → AbcFirstPass Q e o j v y →
        AbcFanFull Q e o l m u v y := by
  obtain ⟨r,l,m,u,v,A,hr,nr,_,Fr,gap,pr,pl,hu,cu,FA,Av,cover⟩ := family
  have pd := abc_leg_two_prime w two
  have hp := abc_power_count w pd.1 dt
  have np := abc_power_live w pd.1 pd.2.1 dt
  have hl := count_mul w hp hr pr
  have lm : CountDvd Q e o l m := ⟨p,hp,aq_comm w pl (cd_axis w hl)⟩
  have hv := count_mul w (abc_power_count w (count_mul w pd.1 pd.1 four) FA) hu Av
  obtain ⟨x,first⟩ := abc_first_exists w hj hv
  have all : ∀ y, rc_count Q e o y → (¬ SameRow Q y o) → AbcFirstPass Q e o j v y →
      AbcFanFull Q e o l m u v y :=
    fun _ => abc_fan_full w hl (aq_live w pr np nr) lm cover
  exact ⟨l,m,u,v,x,hu,cu,⟨r,A,hr,nr,Fr,gap,pr,pl,FA,Av⟩,first,
    all x first.1 first.2.1 ((first.2.2 x first.1).mpr (cd_self w first.1)),all⟩

/-- For a selected c, the induced observation starts at or above c.
    Its index can be raised to the one supplied by the test. -/
theorem abc_fan_tail (w : rw_marked Q e o f M D P)
    (test : AbcFanOmit Q e o) : AbcTail Q e o := by
  intro k hk nk
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨l,kl⟩ := plus k e
  obtain ⟨K,ll⟩ := plus l l
  have hl := rc_succ hk kl
  obtain ⟨d,F,t,p,j,i,H,Z,two,four,dt,hj,_,ji,pK,Hi,hZ,nZ,no⟩ :=
    test K (count_add w hl hl ll) (abc_add_live w hl hl (roc_live w hk kl) ll)
  obtain ⟨J,I,_,_,JI,pI,send⟩ := abc_fan_force w two four dt hk nk kl ll
  have IH := am_congr w pI pK am_refl am_refl
  have Ii := within_trans w (show Within Q e o I H from
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr IH⟩) Hi
  have Jj := abc_first_narrow_cancel w (an_swap w JI) (an_swap w ji) Ii
  refine ⟨Z,hZ,nZ,?_⟩
  intro a b c n r h x y point kh ck rh yx
  have pick := (abc_common_height w).mpr ⟨a,b,n,r,h,x,y,point,kh,ck,rh,yx⟩
  obtain ⟨L,m,u,v,X',hu,cu,win,first,full,_⟩ :=
    abc_fan_input w two four dt hj (send j hj Jj c pick)
  exact within_trans w cu ((abc_order w hu hZ).resolve_right
    (fun Zu => no L m u v X' hu Zu win first full))

theorem abc_fan_iff (w : rw_marked Q e o f M D P) :
    (AbcUniform Q e o ↔ AbcFanOmit Q e o) ∧ (AbcUniform Q e o ↔ AbcFanSparse Q e o) := by
  have forward := abc_fan_sparse w
  have step := abc_fan_omit w
  have back := fun test => abc_tail_uniform w (abc_fan_tail w test)
  exact ⟨⟨fun h => step (forward h),back⟩,⟨forward,fun h => back (step h)⟩⟩

#print axioms abc_fan_omit
#print axioms abc_fan_input
#print axioms abc_fan_tail
#print axioms abc_fan_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
