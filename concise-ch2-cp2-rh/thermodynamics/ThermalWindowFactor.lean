import ThermalWindowBox
import ThermalMultiplier

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- With the contact gap as step, the two gap windows count m
    and one. A grid with k steps to the contact gap has k^4
    times as many ordered reports in their four slots. -/
theorem thermal_window_factor (w : rw_marked Q e o f M D P)
    (cm : rc_count Q e o m) (pm : ro_positive Q e o m) (um : am_mul Q e o u m d)
    (pu : ro_positive Q e o u) (mm : am_mul Q e o m m J)
    (vz : IntrinsicSum Q v z e) (pz : ro_positive Q e o z)
    (rd : SpanReach Q e o v d) (ru : SpanReach Q e o v u)
    (box : WindowBox Q e o v z d d u u Y) :
    ∃ k l t, RankRange Q e o (WindowRank Q e o v z u) k ∧
      am_mul Q e o z k u ∧ am_mul Q e o k k l ∧ am_mul Q e o l l t ∧ am_mul Q e o t J Y := by
  obtain ⟨_,k,ck,zk⟩ := (thermal_span_rank w vz pz).mp ru
  have pk : ro_positive Q e o k :=
    ⟨roc_nonnegative w ck,fun ko => pu.2 ((am_zero w zk).mpr (.inr ko))⟩
  obtain ⟨a,km,_⟩ := am_total w (am_star_axis w (rc_self w ck)) m
  have mk := aq_comm w km (ad_axis w mm)
  obtain ⟨j,ak,jj⟩ := thermal_window_square w vz pz rd ru (count_mul w ck cm km)
    (ro_times w pk pm km) (thermal_reassociate w zk km um) ck pk zk box
  obtain ⟨l,kk,_⟩ := am_total w (ad_axis w km) k
  obtain ⟨t,ll,_⟩ := am_total w (am_closed w kk (ad_axis w km)) l
  have lm := aq_comm w (thermal_reassociate w mk kk ak) (ad_axis w ll)
  exact ⟨k,l,t,⟨ck,pk,fun _ => thermal_window_rank w vz pz ru ck zk⟩,
    zk,kk,ll,aq_quad w lm lm ll mm jj⟩

/-- If the gap count scales, the other two counts must scale by
    exactly the same amount, since the calibrated product is live. -/
theorem thermal_window_transfer (w : rw_marked Q e o f M D P)
    (pz : ro_positive Q e o Z)
    (dn : am_mul Q e o d N W) (dz : am_mul Q e o d Z J)
    (bn : am_mul Q e o b N x) (bz : am_mul Q e o b Z y)
    (tj : am_mul Q e o t J y) :
    am_mul Q e o t d b ∧ am_mul Q e o t W x := by
  obtain ⟨_,td,_⟩ := am_total w (ad_axis w tj) d
  have rz := am_star_axis w (ro_self w pz.1)
  have eq := (am_cancel w pz.2 (aq_comm w (am_compose w td dz tj) rz)
    (aq_comm w bz rz)).mpr am_refl
  have tb := am_move w td am_refl am_refl eq
  exact ⟨tb,thermal_reassociate w tb dn bn⟩

/-- Any other width retaining the least grid strictly increases
    the three positive counts. -/
theorem thermal_window_size (w : rw_marked Q e o f M D P)
    (pz : ro_positive Q e o z) (ck : rc_count Q e o k) (pk : ro_positive Q e o k)
    (zk : am_mul Q e o z k u) (kk : am_mul Q e o k k l) (ll : am_mul Q e o l l t) :
    (SameRow Q z u ∧ SameRow Q t e) ∨
    (ro_less Q e o z u ∧ ro_less Q e o e t ∧
      ∀ a b, ro_positive Q e o a → am_mul Q e o t a b → ro_less Q e o a b) := by
  obtain ⟨i,ci,ie⟩ := (rc_cases ck).resolve_left pk.2
  have rz := ad_axis w zk
  rcases rc_cases ci with io|⟨_,cj,je⟩
  · have ke := am_rev ((rc_add_zero w io).mp (an_swap w ie))
    have le := am_congr w kk am_one_left ke ke
    exact .inl ⟨am_congr w (am_one_right w rz) zk am_refl (am_rev ke),
      am_congr w ll am_one_left le le⟩
  have ek : ro_less Q e o e k := ⟨i,⟨roc_nonnegative w ci,roc_live w cj je⟩,an_swap w ie⟩
  have kl := (ro_dilate w pk (am_one_right w (ad_axis w kk)) kk).mp ek
  have el := ro_trans w ek kl
  have lt := (ro_dilate w (ro_times w pk pk kk) (am_one_right w (ad_axis w ll)) ll).mp el
  have et := ro_trans w el lt
  refine .inr ⟨(ro_dilate w pz (am_one_right w rz) zk).mp ek,et,?_⟩
  intro a b pa ta
  have ra := am_star_axis w (ro_self w pa.1)
  exact (ro_dilate w pa (am_one_right w ra) (aq_comm w ta ra)).mp et

#print axioms thermal_window_factor
#print axioms thermal_window_transfer
#print axioms thermal_window_size
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
