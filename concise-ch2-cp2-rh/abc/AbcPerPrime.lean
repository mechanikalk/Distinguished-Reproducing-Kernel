import AbcCharge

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

/-- The same two indices can be applied in either order. -/
theorem abc_swap_indices (w : rw_marked Q e o f M D P)
    (hj : rc_count Q e o j) (hk : rc_count Q e o k)
    (dj : rpow_at Q e o d j u) (dk : rpow_at Q e o d k t)
    (uk : rpow_at Q e o u k x) (tj : rpow_at Q e o t j y) : SameRow Q x y := by
  obtain ⟨l,_,jk⟩ := cd_mul w hj hk
  exact rpow_unique w (abc_power_iterate w dj uk jk)
    (abc_power_iterate w dk tj (aq_comm w jk (cd_axis w hk)))

/-- At fixed d and k absorb one factor of d per distinct prime.
    The multiplier is constructed before the input. -/
def AbcPerPrime (Q : X → X → Prop) (e o d k B : X) : Prop :=
  ∀ n r j u h, rc_count Q e o n → (¬ SameRow Q n o) → AbcRadical Q e o n r →
    CountLength Q e o r j → rpow_at Q e o d j u → am_mul Q e o u r h →
    AbcEstimate Q e o h r k B

theorem abc_per_prime (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (hk : rc_count Q e o k) :
    ∃ B, rc_count Q e o B ∧ (¬ SameRow Q B o) ∧ AbcPerPrime Q e o d k B := by
  obtain ⟨t,dk,ht,nt,_⟩ := abc_power w hd nd hk
  obtain ⟨B,hB,nB,all⟩ := abc_distinct_bound w ht
  refine ⟨B,hB,nB,?_⟩
  rintro n r j u h hn nn rad len dj ur x y z ⟨hx,⟨l,kl,rl⟩,by'⟩
  have hj := tally_output w (length_weight w) len
  obtain ⟨U,uk,hU,_⟩ := abc_power w (abc_power_count w hd dj) (abc_power_live w hd nd dj) hk
  obtain ⟨V,tj,_⟩ := abc_power w ht nt hj
  have uv := abc_swap_indices w hj hk dj dk uk tj
  obtain ⟨s,_,bs⟩ := cd_mul w hB rad.1
  obtain ⟨g,hg,vg⟩ := all n r j V s hn nn rad len tj bs
  have us : Within Q e o U s := ⟨g,hg,(ag_rows w (am_rev uv) am_refl am_refl).mp vg⟩
  obtain ⟨p,_,rk,_⟩ := rpow_total w (cd_axis w rad.1) hk
  exact abc_mul_mono w hU (abc_power_count w rad.1 rk) us (abc_within_self w p)
    ((rpow_product w ur uk rk).mp hx) (am_compose w bs ((rpow_step w rk kl).mp rl) by')

/-- Transport an estimate through multiplication of the height.
    Keep the multiplier for the remaining factor visible. -/
theorem abc_scale_height (w : rw_marked Q e o f M D P)
    (hh : rc_count Q e o h) (hv : rc_count Q e o v) (hB : rc_count Q e o b)
    (hr : rc_count Q e o r) (vh : am_mul Q e o v h t) (vk : rpow_at Q e o v k g)
    (gb : am_mul Q e o g b s) (bound : AbcEstimate Q e o h r k b) :
    AbcEstimate Q e o t r k s := by
  rintro x y z ⟨tx,⟨l,kl,rl⟩,sy⟩
  obtain ⟨p,_,hk,_⟩ := rpow_total w (cd_axis w hh) (rpow_count vk)
  obtain ⟨q,hq,bq⟩ := cd_mul w hB (abc_power_count w hr rl)
  have hg := abc_power_count w hv vk
  obtain ⟨Z,_,gz⟩ := cd_mul w hg hq
  have zZ := am_assoc w gb bq sy gz
  exact abc_mul_mono w hg hq (abc_within_self w g) (bound p y q ⟨hk,⟨l,kl,rl⟩,bq⟩)
    ((rpow_product w vh vk hk).mp tx) (am_move w gz am_refl am_refl (am_rev zZ))

#print axioms abc_swap_indices
#print axioms AbcPerPrime
#print axioms abc_per_prime
#print axioms abc_scale_height
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
