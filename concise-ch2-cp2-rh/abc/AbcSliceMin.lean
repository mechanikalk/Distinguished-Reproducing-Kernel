import AbcOutputLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f A B F T u v k l i h x y z : X}

/-- For the least of AB, AF and BF, compare the first l+k factors
    with AB and the last two with AF and BF. The resulting product
    is exactly the square of (AB)^l F. -/
theorem abc_slice_min (w : rw_marked Q e o f M D P)
    (hA : rc_count Q e o A) (hB : rc_count Q e o B) (hF : rc_count Q e o F)
    (AB : am_mul Q e o A B T) (AF : am_mul Q e o A F u) (BF : am_mul Q e o B F v)
    (hk : rc_count Q e o k) (kl : IntrinsicSum Q k e l)
    (ll : IntrinsicSum Q l l i) (ih : IntrinsicSum Q i e h)
    (Tl : rpow_at Q e o T l x) (xF : am_mul Q e o x F y) (yy : am_mul Q e o y y z) :
    ∃ p q, (SameRow Q p T ∨ SameRow Q p u ∨ SameRow Q p v) ∧
      rpow_at Q e o p h q ∧ Within Q e o q z := by
  have hT := count_mul w hA hB AB
  have hu := count_mul w hA hF AF
  have hv := count_mul w hB hF BF
  have least : ∃ p, rc_count Q e o p ∧ (SameRow Q p T ∨ SameRow Q p u ∨ SameRow Q p v) ∧
      Within Q e o p T ∧ Within Q e o p u ∧ Within Q e o p v := by
    have pair : ∃ a, rc_count Q e o a ∧ (SameRow Q a T ∨ SameRow Q a u ∨ SameRow Q a v) ∧
        Within Q e o a T ∧ Within Q e o a u := by
      rcases rc_distance w hT hu with ⟨g,hg,Tg|ug⟩
      · exact ⟨T,hT,.inl am_refl,abc_within_self w T,g,hg,Tg⟩
      exact ⟨u,hu,.inr (.inl am_refl),⟨g,hg,ug⟩,abc_within_self w u⟩
    obtain ⟨a,ha,which,aT,au⟩ := pair
    rcases rc_distance w ha hv with ⟨b,hb,ab|vb⟩
    · exact ⟨a,ha,which,aT,au,b,hb,ab⟩
    have va : Within Q e o v a := ⟨b,hb,vb⟩
    exact ⟨v,hv,.inr (.inr am_refl),within_trans w va aT,within_trans w va au,abc_within_self w v⟩
  obtain ⟨p,hp,which,pT,pu,pv⟩ := least
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨j,lk⟩ := plus l k
  obtain ⟨d,two⟩ := plus e e
  have ji := (rc_add_step w kl lk).mp ll
  have jd := az_rotate w ji two ih
  have hj := count_add w (rpow_count Tl) hk lk
  obtain ⟨r,_,Tr,_⟩ := rpow_total w (cd_axis w hT) hj
  have hr := abc_power_count w hT Tr
  have hx := abc_power_count w hT Tl
  obtain ⟨a,_,xx⟩ := cd_mul w hx hx
  obtain ⟨b,_,FF⟩ := cd_mul w hF hF
  obtain ⟨s,hs,uv⟩ := cd_mul w hu hv
  have rT := aq_comm w ((rpow_step w Tr ji).mp (rpow_add w Tl Tl ll xx)) (cd_axis w hr)
  have Tb := aq_quad w AF BF AB FF uv
  have ab := aq_quad w xF xF xx FF yy
  obtain ⟨t,_,rt⟩ := cd_mul w hr hs
  have rs := am_move w rt am_refl am_refl (am_rev (am_assoc w rT Tb ab rt))
  obtain ⟨g,_,pg,_⟩ := rpow_total w (cd_axis w hp) hj
  have hg := abc_power_count w hp pg
  obtain ⟨m,hm,pp⟩ := cd_mul w hp hp
  obtain ⟨q,_,gm⟩ := cd_mul w hg hm
  have pm := rpow_succ (rpow_one w (cd_axis w hp)) two pp
  exact ⟨p,q,which,rpow_add w pg pm jd gm,abc_mul_mono w hg hs
    (abc_power_mono w hp hT pT pg Tr) (abc_mul_mono w hp hv pu pv pp uv) gm rs⟩

#print axioms abc_slice_min
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
