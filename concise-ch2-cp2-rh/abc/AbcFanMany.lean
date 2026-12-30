import AbcFanReturn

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

variable {F H A B K L W : X}

/-- For every j beyond 4(k+1)W the same degree p > W works
    for all the source heights. Every passing input at its window
    then carries more than W distinct divisor squares. -/
def AbcFanMany (Q : X → X → Prop) (e o d F j p W c : X) : Prop :=
  ∃ l m u v x y, rc_count Q e o u ∧ Within Q e o c u ∧
    rpow_at Q e o d p y ∧ Within Q e o y u ∧
    AbcFanWindow Q e o F p l m u v ∧ AbcFirstInput Q e o j v x ∧ AbcFanFull Q e o l m u v x ∧
    ∀ a, rc_count Q e o a → (¬ SameRow Q a o) → AbcFirstPass Q e o j v a →
      ¬ AbcAtMost Q e o W (fun b g h =>
        SameRow Q b g ∧ SameRow Q b h ∧ AbcFanDivisor Q e o l u v a b)

theorem abc_fan_many (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (four : am_mul Q e o d d F)
    (dt : rpow_at Q e o d t p) (hj : rc_count Q e o j)
    (Wp : Smaller Q e o W p) (family : AbcFanFamily Q e o d F p j c) :
    AbcFanMany Q e o d F j p W c := by
  obtain ⟨l,m,u,v,x,hu,cu,win,first,full,all⟩ := abc_fan_input w two four dt hj family
  have copy := win
  obtain ⟨r,_,hr,nr,Fr,⟨b,z,⟨a,ha,aa⟩,_,_,rb,zu⟩,pr,pl,_⟩ := copy
  have pd := abc_leg_two_prime w two
  have hp := abc_power_count w pd.1 dt
  have np := abc_power_live w pd.1 pd.2.1 dt
  have hb := count_mul w ha ha aa
  have dr := cd_trans w (show CountDvd Q e o d F from ⟨d,pd.1,four⟩) Fr
  have dz := within_trans w (divisor_within w pd.1 nr dr) (show Within Q e o r z from ⟨b,hb,rb⟩)
  obtain ⟨y,dy,_⟩ := abc_power w pd.1 pd.2.1 hp
  refine ⟨l,m,u,v,x,y,hu,cu,dy,abc_power_mono w pd.1 (count_add w hr hb rb) dz dy zu,
    win,first,full,?_⟩
  intro Y hY nY pass bound
  exact read_no_back w Wp (abc_fan_lower w hp (count_mul w hp hr pr) (aq_live w pr np nr)
    pl hu (all Y hY nY pass) bound)

theorem abc_fan_all (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (four : am_mul Q e o d d F)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o)
    (kl : IntrinsicSum Q k e l) (ll : IntrinsicSum Q l l b) (bb : IntrinsicSum Q b b B)
    (hW : rc_count Q e o W) (nW : ¬ SameRow Q W o)
    (hj : rc_count Q e o j) (BW : am_mul Q e o B W H) (Hj : Smaller Q e o H j) :
    ∃ t p, rpow_at Q e o d t p ∧ Smaller Q e o W p ∧
      ∀ c, AbcEarlyHeight Q e o k c → AbcFanMany Q e o d F j p W c := by
  obtain ⟨i,ji⟩ := (an_group w).reversible.toProbeSum.total j e
  obtain ⟨t,p,T,dt,Wp,pb,Ti⟩ := abc_fan_index w two (rc_succ hk kl) ll bb hW ji BW Hj (.inr nW)
  obtain ⟨J,I,_,_,JI,pI,send⟩ := abc_fan_force w two four dt hk nk kl ll
  have IT := am_congr w pI pb am_refl am_refl
  have Ii := within_trans w (show Within Q e o I T from
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr IT⟩) Ti
  have Jj := abc_first_narrow_cancel w (an_swap w JI) (an_swap w ji) Ii
  exact ⟨t,p,dt,Wp,fun c hit => abc_fan_many w two four dt hj Wp (send j hj Jj c hit)⟩

/-- Starting at nine and index five gives an unconditional
    obstruction for every W positive and every j > 24W. -/
theorem abc_fan_nine (w : rw_marked Q e o f M D P) :
    ∃ d F k l b B h c, IntrinsicSum Q e e d ∧ am_mul Q e o d d F ∧ IntrinsicSum Q F e k ∧
      IntrinsicSum Q k e l ∧ IntrinsicSum Q l l b ∧ IntrinsicSum Q b b B ∧
      IntrinsicSum Q d e h ∧ am_mul Q e o h h c ∧
      ∀ W j H, rc_count Q e o W → (¬ SameRow Q W o) → rc_count Q e o j →
        am_mul Q e o B W H → Smaller Q e o H j →
        ∃ t p, rpow_at Q e o d t p ∧ Smaller Q e o W p ∧ AbcFanMany Q e o d F j p W c := by
  obtain ⟨d,h,F,k,c,two,three,four,five,hh,nine⟩ := abc_column_seed w
  have hd := rc_succ (count_one w) two
  have hF := count_mul w hd hd four
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨l,kl⟩ := plus k e
  obtain ⟨b,ll⟩ := plus l l
  obtain ⟨B,bb⟩ := plus b b
  refine ⟨d,F,k,l,b,B,h,c,two,four,five,kl,ll,bb,three,hh,?_⟩
  intro W j H hW nW hj BW Hj
  obtain ⟨t,p,dt,Wp,all⟩ := abc_fan_all w two four (rc_succ hF five) (roc_live w hF five)
    kl ll bb hW nW hj BW Hj
  exact ⟨t,p,dt,Wp,all c nine⟩

#print axioms AbcFanMany
#print axioms abc_fan_many
#print axioms abc_fan_all
#print axioms abc_fan_nine
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
