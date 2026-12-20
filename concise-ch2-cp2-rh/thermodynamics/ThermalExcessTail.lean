import ThermalExcessCore
import ThermalExcessGain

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

/-- The same retained report supplies the weighted energy and
    the cold temperature. Beyond six times a requested gain,
    every such reading resolves both the energy gap and the
    entire direct cold entropy interval at once. -/
theorem thermal_excess_tail (w : rw_marked Q e o f M D₀ P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s) (five : IntrinsicSum Q r s k)
    (four : am_mul Q e o r r c) (six : am_mul Q e o s r g)
    (nine : am_mul Q e o s s d) (gg : am_mul Q e o g g H) (half : am_mul Q e o r B e)
    (pa : ro_positive Q e o a) (ag : am_mul Q e o a g b)
    (bi : RadialLe Q e o b i) (energy : WeightedEnergy Q e o K L r s k i T S E) :
    ∃ x y p A N l u v, IntrinsicSum Q B x E ∧ ro_positive Q e o x ∧
      am_mul Q e o a x y ∧ ro_less Q e o y e ∧
      ContactModes Q e o K L r s i S p A N ∧ EntropyBand Q e o A N l u ∧
      IntrinsicSum Q A A u ∧ ro_positive Q e o S ∧ ro_less Q e o S p ∧
      ro_less Q e o p l ∧ RadialLe Q e o l u ∧ am_mul Q e o a u v ∧ ro_less Q e o v e := by
  obtain ⟨_,pg,_,cg⟩ := thermal_excess_units w two three four six
  have pb := ro_times w pa pg ag
  have pi := (ro_pos_iff w).mpr (thermal_strict_weak w ((ro_pos_iff w).mp pb) bi)
  obtain ⟨m,p,_,_,_,_,_,_,_,_,_,L,_,x,_,_,_,_,_,_,_,_,_,_,_,_,im,_,_,
    ⟨A,N,contact⟩,_,_,ml,_,_,bx,px,lx,_⟩ :=
    thermal_excess_core w ee kc lp two three five four six nine gg half pi.2 energy
  have bl := thermal_le_lt w (thermal_le_trans w bi im) ml
  have pl := (ro_pos_iff w).mpr (ro_trans w ((ro_pos_iff w).mp pb) bl)
  obtain ⟨_,y,ab,ax,crit⟩ := thermal_excess_gain w pl lx a pa
  have ye := crit.mpr (ro_lt_rows w bl (am_congr w ag ab am_refl am_refl) am_refl)
  obtain ⟨ps,sp,_,_,l,u,t,_,im',mp,band,aa,lo,lu,ut,cp⟩ :=
    thermal_cold_read w ee kc lp two three five four pi.2 contact
  obtain ⟨v,au,_⟩ := am_total w (ad_axis w ag) u
  obtain ⟨_,at',_⟩ := am_total w (ad_axis w ag) t
  obtain ⟨_,ac,_⟩ := am_total w (ad_axis w ag) c
  have dp := am_compose w ac cp at'
  have pp := (ro_pos_iff w).mpr (ro_trans w ((ro_pos_iff w).mp ps) sp)
  have dm := thermal_strict_weak w ((ro_dilate w pa ac ag).mp cg) (thermal_le_trans w bi im')
  have te := (ro_dilate w pp (aq_comm w dp (ad_axis w (am_reverse w mp))) (am_reverse w mp)).mp dm
  exact ⟨x,y,p,A,N,l,u,v,bx,px,ax,ye,contact,band,aa,ps,sp,lo,lu,au,
    ro_trans w ((ro_dilate w pa au at').mp ut) te⟩

#print axioms thermal_excess_tail
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
