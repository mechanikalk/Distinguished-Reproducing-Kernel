import ThermalExcessContract
import ThermalExcessTail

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

/-- Compare a candidate with all differences from a reference
    reading. Neither the reference nor a value of the difference
    is specified in this test. -/
def EnergyLower (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (r s k B z : X) : Prop :=
  ∀ i T S E x, ¬ SameRow Q i o → WeightedEnergy Q e o K L r s k i T S E →
    IntrinsicSum Q B x E → RadialLe Q e o z x

/-- The positive lower bounds are exactly the positive rows
    that remain below the unit after multiplication by every
    positive count. Doubling preserves this property. -/
theorem thermal_excess_lower (w : rw_marked Q e o f M D₀ P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s) (five : IntrinsicSum Q r s k)
    (four : am_mul Q e o r r c) (six : am_mul Q e o s r g)
    (nine : am_mul Q e o s s d) (gg : am_mul Q e o g g H) (half : am_mul Q e o r B e) :
    ∀ z, ro_positive Q e o z →
      (EnergyLower Q e o K L r s k B z ↔
        ∀ a, rc_count Q e o a → ¬ SameRow Q a o →
          ∃ b, am_mul Q e o a z b ∧ ro_less Q e o b e) ∧
      (EnergyLower Q e o K L r s k B z →
        ∃ y, IntrinsicSum Q z z y ∧ ro_less Q e o z y ∧ EnergyLower Q e o K L r s k B y) := by
  have characterize : ∀ z, ro_positive Q e o z →
      (EnergyLower Q e o K L r s k B z ↔
        ∀ a, rc_count Q e o a → ¬ SameRow Q a o →
          ∃ b, am_mul Q e o a z b ∧ ro_less Q e o b e) := by
    intro z pz
    obtain ⟨cg,pg,eg,_⟩ := thermal_excess_units w two three four six
    constructor
    · intro bound a ca na
      have pa : ro_positive Q e o a := ⟨roc_nonnegative w ca,na⟩
      obtain ⟨i,ag,_⟩ := am_total w (am_star_axis w (rc_self w ca)) g
      have ni := (ro_times w pa pg ag).2
      obtain ⟨T,S,E,energy⟩ :=
        thermal_excess_reading w ee kc lp two three five four (count_mul w ca cg ag) ni
      obtain ⟨_,_,_,_,_,_,_,_,bx,_,ax,ye,_⟩ :=
        thermal_excess_tail w ee kc lp two three five four six nine gg half pa ag (thermal_le_same w am_refl) energy
      obtain ⟨b,az,_⟩ := am_total w (ad_axis w ag) z
      exact ⟨b,az,thermal_le_lt w (thermal_le_scale w pa.1 (bound _ _ _ _ _ ni energy bx) az ax) ye⟩
    intro small i T S E x ni energy bx
    obtain ⟨l,j,_,pl,_,cj,lj,bx',_,lx'⟩ :=
      thermal_excess_scale w ee kc lp two three five four six nine gg half ni energy
    have lx := am_move w lx' am_refl ((an_group w).cancel bx' bx am_refl) am_refl
    have pj := (ro_pos_iff w).mpr (ro_trans w ((ro_pos_iff w).mp pl) lj)
    obtain ⟨_,jz,le⟩ := small j cj pj.2
    obtain ⟨_,lz,_⟩ := am_total w (ad_axis w lx) z
    have rz := am_star_axis w (ro_self w pz.1)
    have lt := (ro_dilate w pz (aq_comm w lz rz) (aq_comm w jz rz)).mp lj
    exact thermal_weak ((ro_dilate w pl lz lx).mpr (ro_trans w (ro_trans w lt le) eg))
  intro z pz
  refine ⟨characterize z pz,?_⟩
  intro bound
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  obtain ⟨y,rz,_⟩ := am_total w (ad_axis w four) z
  have zz := (ri_double w two).mp rz
  refine ⟨y,zz,⟨z,pz,zz⟩,(characterize y (ro_times w pr pz rz)).mpr ?_⟩
  intro a ca na
  have pa : ro_positive Q e o a := ⟨roc_nonnegative w ca,na⟩
  obtain ⟨b,ar',_⟩ := am_total w (am_star_axis w (rc_self w ca)) r
  obtain ⟨t,bt,te⟩ := (characterize z pz).mp bound b
    (count_mul w ca (rc_succ (count_one w) two) ar') (ro_times w pa pr ar').2
  exact ⟨t,thermal_reassociate w ar' rz bt,te⟩

#print axioms EnergyLower
#print axioms thermal_excess_lower
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
