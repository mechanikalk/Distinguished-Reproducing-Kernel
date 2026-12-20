import AbcOccurrenceMinimum
import AbcOccurrenceSharp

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

/-- The least common multiple t absorbs the multiplicities. The
    fixed charge d on each distinct prime is paid for separately.
    The two bounds use complementary factors of the same count. -/
theorem abc_occurrence_weight (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) :
    ∃ H, rc_count Q e o H ∧ (¬ SameRow Q H o) ∧ ∀ n r j t v z x y,
      rc_count Q e o n → (¬ SameRow Q n o) → AbcRadical Q e o n r →
      CountLength Q e o r j → AbcOccurrenceMinimum Q e o n t →
      rpow_at Q e o d j v → am_mul Q e o v t z →
      rpow_at Q e o z k x → am_mul Q e o H n y → Within Q e o x y := by
  obtain ⟨A,dk,hA,nA,_⟩ := abc_power w hd nd hk
  obtain ⟨B,hB,nB,all⟩ := abc_distinct_bound w hA
  obtain ⟨C,hC,nC,cover⟩ := abc_occurrence_sharp w hk nk
  obtain ⟨H,hH,BC⟩ := cd_mul w hB hC
  refine ⟨H,hH,aq_live w BC nB nC,?_⟩
  intro n r j t v z x y hn nn rad len least dj vt zk Hn
  obtain ⟨u,hu,nu,ru,_⟩ := abc_repeat w hn nn rad
  obtain ⟨T,U,V,hT,nT,full,Tk,Cu,UV,_⟩ := cover n r u hn nn rad hu nu ru
  obtain ⟨ht,nt,_,min⟩ := least
  have le := divisor_within w ht nT (min T hT full)
  obtain ⟨p,tk,_⟩ := abc_power w ht nt hk
  have pV := within_trans w (abc_power_mono w ht hT le tk Tk) UV
  have hj := tally_output w (length_weight w) len
  obtain ⟨q,vk,hq,_⟩ := abc_power w (abc_power_count w hd dj) (abc_power_live w hd nd dj) hk
  obtain ⟨b,Aj,_⟩ := abc_power w hA nA hj
  have Aq := rpow_move w Aj am_refl am_refl (am_rev (abc_swap_indices w hj hk dj dk vk Aj))
  obtain ⟨s,_,Br⟩ := cd_mul w hB rad.1
  have qs := all n r j q s hn nn rad len Aq Br
  exact abc_mul_mono w hq (count_mul w hC hu Cu) qs pV ((rpow_product w vt vk tk).mp zk)
    (aq_quad w BC ru Br Cu Hn)

#print axioms abc_occurrence_weight
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
