import ThermalColdTail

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

/-- For scalar precision the exact obstruction is cofinality of
    the recovered counts. The forward direction permits any entropy
    interval and any positive stage for each requested gain. -/
theorem thermal_cold_entropy_iff (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s) (five : IntrinsicSum Q r s k)
    (four : am_mul Q e o r r c) :
    (∀ g, ro_positive Q e o g → ∃ n T p A N l u v, ¬ SameRow Q n o ∧
      ContactModes Q e o K L r s n T p A N ∧ EntropyBand Q e o A N l u ∧
      am_mul Q e o g u v ∧ ro_less Q e o v e) ↔
    ∀ g, ro_positive Q e o g → ∃ i, rc_count Q e o i ∧ ro_less Q e o g i := by
  constructor
  · intro small g pg
    obtain ⟨n,T,p,A,N,l,u,v,nz,obs,band,gu,ve⟩ := small g pg
    obtain ⟨pt,tp,all,m,_,_,_,cm,_,mp,_⟩ :=
      thermal_cold_read w ee kc lp two three five four nz obs
    obtain ⟨_,gp,_⟩ := am_total w (ad_axis w gu) p
    have lt := ro_trans w ((ro_dilate w pg gp gu).mp (all l u band)) ve
    have pp := (ro_pos_iff w).mpr (ro_trans w ((ro_pos_iff w).mp pt) tp)
    exact ⟨m,cm,(ro_dilate w pp (aq_comm w gp (ad_axis w (am_reverse w mp)))
      (am_reverse w mp)).mpr lt⟩
  intro cofinal g pg
  obtain ⟨i,ci,gi⟩ := cofinal g pg
  have pi := (ro_pos_iff w).mpr (ro_trans w ((ro_pos_iff w).mp pg) gi)
  obtain ⟨_,n,_,_,cn,nz,after⟩ := thermal_cold_tail w ee kc lp two three five four i ci pi.2
  obtain ⟨⟨T,p,A,N,obs⟩,all⟩ := after n cn (thermal_le_same w am_refl)
  obtain ⟨l,u,v,band,_,pt,tp,pl,lu,iu,ve⟩ := all T p A N obs
  have pu := (ro_pos_iff w).mpr (thermal_strict_weak w
    (ro_trans w ((ro_pos_iff w).mp pt) (ro_trans w tp pl)) lu)
  have ru := am_star_axis w (ro_self w pu.1)
  obtain ⟨y,gu,_⟩ := am_total w (am_star_axis w (ro_self w pg.1)) u
  have yv := (ro_dilate w pu (aq_comm w gu ru) (aq_comm w iu ru)).mp gi
  exact ⟨n,T,p,A,N,l,u,y,nz,obs,band,gu,ro_trans w yv ve⟩

#print axioms thermal_cold_entropy_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
