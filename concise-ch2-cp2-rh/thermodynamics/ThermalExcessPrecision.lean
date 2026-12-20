import ThermalExcessTail
import ThermalExcessContract
import ThermalColdEntropyTest

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- A single sufficiently small gap gives a recovered count
    exceeding the requested gain. No particular stage or
    representative is fixed in advance. -/
theorem thermal_excess_witness (w : rw_marked Q e o f M D₀ P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s) (five : IntrinsicSum Q r s k)
    (four : am_mul Q e o r r c) (six : am_mul Q e o s r g)
    (nine : am_mul Q e o s s d) (gg : am_mul Q e o g g H) (half : am_mul Q e o r B e)
    (ni : ¬ SameRow Q i o) (energy : WeightedEnergy Q e o K L r s k i T S E)
    (bx : IntrinsicSum Q B x E) (pa : ro_positive Q e o a)
    (ax : am_mul Q e o a x v) (ve : ro_less Q e o v e) :
    ∃ j, rc_count Q e o j ∧ ro_less Q e o a j := by
  obtain ⟨_,j,_,pl,_,cj,lj,bx',_,lx⟩ :=
    thermal_excess_scale w ee kc lp two three five four six nine gg half ni energy
  obtain ⟨_,_,ag,ay,crit⟩ := thermal_excess_gain w pl lx a pa
  have xy := (an_group w).cancel bx bx' am_refl
  have bl := crit.mp (ro_lt_rows w ve (am_congr w ax ay am_refl xy) am_refl)
  have eg := (thermal_excess_units w two three four six).2.2.1
  have ab := (ro_dilate w pa (am_one_right w (ad_axis w ag)) ag).mp eg
  exact ⟨j,cj,ro_trans w (ro_trans w ab bl) lj⟩

/-- Either gain test, on weighted energy or on the upper end
    of a cold entropy interval, detects the same cofinality.
    When it holds both readings work together on every later
    report, at every positive scalar gain. -/
theorem thermal_excess_precision (w : rw_marked Q e o f M D₀ P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s) (five : IntrinsicSum Q r s k)
    (four : am_mul Q e o r r c) (six : am_mul Q e o s r g)
    (nine : am_mul Q e o s s d) (gg : am_mul Q e o g g H) (half : am_mul Q e o r B e) :
    ((∀ a, ro_positive Q e o a → ∃ i T S E x v, ¬ SameRow Q i o ∧
      WeightedEnergy Q e o K L r s k i T S E ∧ IntrinsicSum Q B x E ∧
      am_mul Q e o a x v ∧ ro_less Q e o v e) ↔
     ∀ a, ro_positive Q e o a → ∃ i, rc_count Q e o i ∧ ro_less Q e o a i) ∧
    ((∀ a, ro_positive Q e o a → ∃ i T S E x v, ¬ SameRow Q i o ∧
      WeightedEnergy Q e o K L r s k i T S E ∧ IntrinsicSum Q B x E ∧
      am_mul Q e o a x v ∧ ro_less Q e o v e) ↔
     ∀ a, ro_positive Q e o a → ∃ n T p A N l u v, ¬ SameRow Q n o ∧
      ContactModes Q e o K L r s n T p A N ∧ EntropyBand Q e o A N l u ∧
      am_mul Q e o a u v ∧ ro_less Q e o v e) ∧
    ((∀ a, ro_positive Q e o a → ∃ i T S E x v, ¬ SameRow Q i o ∧
      WeightedEnergy Q e o K L r s k i T S E ∧ IntrinsicSum Q B x E ∧
      am_mul Q e o a x v ∧ ro_less Q e o v e) ↔
     ∀ a, ro_positive Q e o a → ∃ i b, rc_count Q e o i ∧ ¬ SameRow Q i o ∧
      am_mul Q e o a g b ∧ RadialLe Q e o b i ∧
      ∀ j, rc_count Q e o j → RadialLe Q e o i j →
        (∃ T S E, WeightedEnergy Q e o K L r s k j T S E) ∧
        ∀ T S E, WeightedEnergy Q e o K L r s k j T S E →
          ∃ x y p A N l u v, IntrinsicSum Q B x E ∧ ro_positive Q e o x ∧
          am_mul Q e o a x y ∧ ro_less Q e o y e ∧
          ContactModes Q e o K L r s j S p A N ∧ EntropyBand Q e o A N l u ∧
          IntrinsicSum Q A A u ∧ ro_positive Q e o S ∧ ro_less Q e o S p ∧
          ro_less Q e o p l ∧ RadialLe Q e o l u ∧ am_mul Q e o a u v ∧ ro_less Q e o v e) := by
  have forward : (∀ a, ro_positive Q e o a → ∃ i T S E x v, ¬ SameRow Q i o ∧
      WeightedEnergy Q e o K L r s k i T S E ∧ IntrinsicSum Q B x E ∧
      am_mul Q e o a x v ∧ ro_less Q e o v e) →
      ∀ a, ro_positive Q e o a → ∃ i, rc_count Q e o i ∧ ro_less Q e o a i := by
    intro small a pa
    obtain ⟨_,_,_,_,_,_,ni,energy,bx,ax,ve⟩ := small a pa
    exact thermal_excess_witness w ee kc lp two three five four six nine gg half ni energy bx pa ax ve
  have joint : (∀ a, ro_positive Q e o a → ∃ i, rc_count Q e o i ∧ ro_less Q e o a i) →
      ∀ a, ro_positive Q e o a → ∃ i b, rc_count Q e o i ∧ ¬ SameRow Q i o ∧
      am_mul Q e o a g b ∧ RadialLe Q e o b i ∧
      ∀ j, rc_count Q e o j → RadialLe Q e o i j →
        (∃ T S E, WeightedEnergy Q e o K L r s k j T S E) ∧
        ∀ T S E, WeightedEnergy Q e o K L r s k j T S E →
          ∃ x y p A N l u v, IntrinsicSum Q B x E ∧ ro_positive Q e o x ∧
          am_mul Q e o a x y ∧ ro_less Q e o y e ∧
          ContactModes Q e o K L r s j S p A N ∧ EntropyBand Q e o A N l u ∧
          IntrinsicSum Q A A u ∧ ro_positive Q e o S ∧ ro_less Q e o S p ∧
          ro_less Q e o p l ∧ RadialLe Q e o l u ∧ am_mul Q e o a u v ∧ ro_less Q e o v e := by
    intro cofinal a pa
    obtain ⟨b,ag,_⟩ := am_total w (am_star_axis w (ro_self w pa.1)) g
    have pb := ro_times w pa (thermal_excess_units w two three four six).2.1 ag
    obtain ⟨i,ci,bi⟩ := cofinal b pb
    have pi := (ro_pos_iff w).mpr (ro_trans w ((ro_pos_iff w).mp pb) bi)
    refine ⟨i,b,ci,pi.2,ag,thermal_weak bi,?_⟩
    intro j cj ij
    have pj := (ro_pos_iff w).mpr (thermal_strict_weak w ((ro_pos_iff w).mp pi) ij)
    exact ⟨thermal_excess_reading w ee kc lp two three five four cj pj.2,
      fun _ _ _ => thermal_excess_tail w ee kc lp two three five four six nine gg half pa ag
        (thermal_le_trans w (thermal_weak bi) ij)⟩
  have small : (∀ a, ro_positive Q e o a → ∃ i b, rc_count Q e o i ∧ ¬ SameRow Q i o ∧
      am_mul Q e o a g b ∧ RadialLe Q e o b i ∧
      ∀ j, rc_count Q e o j → RadialLe Q e o i j →
        (∃ T S E, WeightedEnergy Q e o K L r s k j T S E) ∧
        ∀ T S E, WeightedEnergy Q e o K L r s k j T S E →
          ∃ x y p A N l u v, IntrinsicSum Q B x E ∧ ro_positive Q e o x ∧
          am_mul Q e o a x y ∧ ro_less Q e o y e ∧
          ContactModes Q e o K L r s j S p A N ∧ EntropyBand Q e o A N l u ∧
          IntrinsicSum Q A A u ∧ ro_positive Q e o S ∧ ro_less Q e o S p ∧
          ro_less Q e o p l ∧ RadialLe Q e o l u ∧ am_mul Q e o a u v ∧ ro_less Q e o v e) →
      ∀ a, ro_positive Q e o a → ∃ i T S E x v, ¬ SameRow Q i o ∧
      WeightedEnergy Q e o K L r s k i T S E ∧ IntrinsicSum Q B x E ∧
      am_mul Q e o a x v ∧ ro_less Q e o v e := by
    intro all a pa
    obtain ⟨i,_,ci,ni,_,_,later⟩ := all a pa
    obtain ⟨⟨T,S,E,energy⟩,test⟩ := later i ci (thermal_le_same w am_refl)
    obtain ⟨x,y,_,_,_,_,_,_,bx,_,ax,ye,_⟩ := test T S E energy
    exact ⟨i,T,S,E,x,y,ni,energy,bx,ax,ye⟩
  have cold := thermal_cold_entropy_iff w ee kc lp two three five four
  exact ⟨⟨forward,fun h => small (joint h)⟩,
    ⟨fun h => cold.mpr (forward h),fun h => small (joint (cold.mp h))⟩,
    ⟨fun h => joint (forward h),small⟩⟩

#print axioms thermal_excess_witness
#print axioms thermal_excess_precision
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
