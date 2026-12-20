import ThermalReturnStage
import ThermalReturnTest
import ThermalExcessTail
import ThermalPairLeast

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

/-- For the least nonempty return the energy test at one gain
    is equivalent both to beating it by a count and to one
    positive retained observation passing that very test. -/
theorem thermal_return_finite (w : rw_marked Q e o f M D₀ P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s) (five : IntrinsicSum Q r s k)
    (four : am_mul Q e o r r c) (six : am_mul Q e o s r g)
    (nine : am_mul Q e o s s d) (gg : am_mul Q e o g g H) (half : am_mul Q e o r B e) (pa : ro_positive Q e o a) :
    (ResolvesEnergy Q e o K L r s B (ReachedRows Q e o K L) a ↔
      ∃ j, rc_count Q e o j ∧ ro_less Q e o a j) ∧
    (ResolvesEnergy Q e o K L r s B (ReachedRows Q e o K L) a ↔
      ∃ i T S E x v, ¬ SameRow Q i o ∧
      WeightedEnergy Q e o K L r s k i T S E ∧ IntrinsicSum Q B x E ∧
      am_mul Q e o a x v ∧ ro_less Q e o v e) := by
  obtain ⟨_,fixed,_⟩ := thermal_pair_least w ee kc lp
  have count : ResolvesEnergy Q e o K L r s B (ReachedRows Q e o K L) a →
      ∃ j, rc_count Q e o j ∧ ro_less Q e o a j := by
    intro small
    obtain ⟨y,b,⟨_,_,run,hy⟩,yy,ab⟩ :=
      thermal_return_detect w ee kc lp two three four six nine half (thermal_pass_step fixed) pa small
    have initial : RadiusPeak Q e o (SameRow Q o) o o := by
      refine ⟨am_refl,ap_zero w o,?_⟩
      intro z t oz zz
      exact thermal_le_same w (ap_unique w zz (ap_compat w (ap_zero w o) oz oz am_refl))
    obtain ⟨_,_,j,_,peak,_,_,counts,_⟩ := thermal_retention_growth w kc lp initial run
    exact ⟨j,counts (rc_null am_refl),thermal_strict_weak w ab (peak.2.2 y b hy yy)⟩
  have stage : (∃ j, rc_count Q e o j ∧ ro_less Q e o a j) → ∃ i T S E x v, ¬ SameRow Q i o ∧
      WeightedEnergy Q e o K L r s k i T S E ∧ IntrinsicSum Q B x E ∧
      am_mul Q e o a x v ∧ ro_less Q e o v e := by
    rintro ⟨j,cj,aj⟩
    have pj := (ro_pos_iff w).mpr (ro_trans w ((ro_pos_iff w).mp pa) aj)
    obtain ⟨cg,pg,_⟩ := thermal_excess_units w two three four six
    have rg := am_star_axis w (rc_self w cg)
    obtain ⟨_,ag,_⟩ := am_total w (am_star_axis w (ro_self w pa.1)) g
    obtain ⟨i,jg,_⟩ := am_total w (am_star_axis w (rc_self w cj)) g
    have ci := count_mul w cj cg jg
    have ni := (ro_times w pj pg jg).2
    have lt := (ro_dilate w pg (aq_comm w ag rg) (aq_comm w jg rg)).mp aj
    obtain ⟨T,S,E,energy⟩ := thermal_excess_reading w ee kc lp two three five four ci ni
    obtain ⟨x,v,_,_,_,_,_,_,bx,_,ax,ve,_⟩ :=
      thermal_excess_tail w ee kc lp two three five four six nine gg half pa ag (thermal_weak lt) energy
    exact ⟨i,T,S,E,x,v,ni,energy,bx,ax,ve⟩
  have read : (∃ i T S E x v, ¬ SameRow Q i o ∧
      WeightedEnergy Q e o K L r s k i T S E ∧ IntrinsicSum Q B x E ∧
      am_mul Q e o a x v ∧ ro_less Q e o v e) →
      ResolvesEnergy Q e o K L r s B (ReachedRows Q e o K L) a := by
    rintro ⟨_,T,S,E,y,b,ni,energy,by',ay,be⟩
    obtain ⟨x,m,p,hx,local'⟩ := thermal_return_stage w ee kc lp ni energy
    exact ⟨x,m,p,T,S,E,y,b,hx,local',by',ay,be⟩
  exact ⟨⟨count,fun h => read (stage h)⟩,⟨fun h => stage (count h),read⟩⟩

#print axioms thermal_return_finite
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
