import AbcParcelTable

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

variable {A E G F Y Z H : X}

/-- The numerical constant is made from the unit. The steps give
    three coordinates, two copies of the height exponent, one copy
    of the support length and three binary codes. -/
def AbcParcelBase (Q : X → X → Prop) (e o d a b g u F : X) : Prop :=
  IntrinsicSum Q e e d ∧ IntrinsicSum Q d e a ∧ IntrinsicSum Q a a b ∧
    IntrinsicSum Q e b g ∧ am_mul Q e o g a u ∧ rpow_at Q e o d u F

theorem abc_parcel_base (w : rw_marked Q e o f M D P) :
    ∃ d a b g u F, AbcParcelBase Q e o d a b g u F ∧
      rc_count Q e o F ∧ (¬ SameRow Q F o) := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨d,two⟩ := plus e e
  obtain ⟨a,three⟩ := plus d e
  obtain ⟨b,six⟩ := plus a a
  obtain ⟨g,seven⟩ := plus e b
  have hd := rc_succ (count_one w) two
  have ha := rc_succ hd three
  have hg := count_add w (count_one w) (count_add w ha ha six) seven
  obtain ⟨u,hu,ga⟩ := cd_mul w hg ha
  obtain ⟨F,du,hF,nF,_⟩ := abc_power w hd (roc_live w (count_one w) two) hu
  exact ⟨d,a,b,g,u,F,⟨two,three,six,seven,ga,du⟩,hF,nF⟩

/-- The width F^t depends on the number of distinct prime rows.
    The same width works at every independent positive scale Y. -/
theorem abc_parcel_band (w : rw_marked Q e o f M D P)
    (base : AbcParcelBase Q e o d a b g u F)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o)
    (rad : AbcRadical Q e o s r) (len : CountLength Q e o r t)
    (Ft : rpow_at Q e o F t H)
    (hY : rc_count Q e o Y) (nY : ¬ SameRow Q Y o) (YY : am_mul Q e o Y Y Z) :
    AbcParcelTable Q e o s Y Z H := by
  obtain ⟨two,three,six,seven,ga,du⟩ := base
  have hd := rc_succ (count_one w) two
  have nd := roc_live w (count_one w) two
  have ha := rc_succ hd three
  have hb := count_add w ha ha six
  have hg := count_add w (count_one w) hb seven
  have ht := rpow_count Ft
  obtain ⟨i,_,dt⟩ := cd_mul w hd ht
  obtain ⟨h,_,at'⟩ := cd_mul w ha ht
  obtain ⟨m,_,bt⟩ := cd_mul w hb ht
  obtain ⟨n,hn,gt⟩ := cd_mul w hg ht
  have group := an_group w
  have tt := ad_right w group two am_one_left am_one_left dt
  have it := ad_right w group three dt am_one_left at'
  have hh := ad_right w group six at' at' bt
  have tm := ad_right w group seven am_one_left bt gt
  obtain ⟨K,dn,hK,_⟩ := abc_power w hd nd hn
  obtain ⟨L,hL,KK⟩ := cd_mul w hK hK
  obtain ⟨v,_,ut⟩ := cd_mul w (count_mul w hg ha ga) ht
  obtain ⟨l,_,gh⟩ := cd_mul w hg (count_mul w ha ht at')
  have lv := am_congr w (am_compose w ga at' gh) ut am_refl am_refl
  have na' := am_compose w gt (aq_comm w at' (cd_axis w ht)) (am_move w gh am_refl am_refl lv)
  obtain ⟨T,_,KL⟩ := cd_mul w hK hL
  have Kd := rpow_add w (rpow_one w (cd_axis w hK)) (rpow_one w (cd_axis w hK)) two KK
  have KT := rpow_succ Kd three KL
  have TH := rpow_unique w (abc_power_iterate w dn KT na') (abc_power_iterate w du Ft ut)
  obtain ⟨W,U,V,hW,WW,UW,VY,cover⟩ := abc_parcel_window w two rad.1
    ((abc_radical_iff w hs ns).mp rad).2.1 len tt it hh tm dn hY nY YY
  exact abc_parcel_table w hs rad hW WW UW VY hK KK (am_move w KL am_refl am_refl TH) cover

#print axioms AbcParcelBase
#print axioms abc_parcel_base
#print axioms abc_parcel_band
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
