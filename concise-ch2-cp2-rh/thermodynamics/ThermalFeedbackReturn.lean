import ThermalDirectionSelect
import ThermalLabelCycle
import ThermalFeedbackSkew
import ThermalFeedbackStages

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

/-- The original input yields both presentations of the return,
    the labels which realize the split, and the feedback test.
    The contact cycle and the thermal observations use one solution. -/
theorem thermal_feedback_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let B := RetainedRows Q e o K L (RetainedRows Q e o K L (SameRow Q o))
    let result :=
      ((∃ p b t, Q p t ∧ ¬ Q b t ∧ CommonLabelReturn Q b) ↔
        (∃ p t, Q p t ∧ ¬ (∀ k, Contact.A Q k t)) ∧ DirectionalEntryReturn Q) ∧
      CommonLabelReturn Q o ∧ DirectionalEntryReturn Q ∧
      (∀ b, L e e b ↔ ∀ k, Contact.A Q k b) ∧
      (∀ x y b, L x y b → (Q x y ↔ L e e b)) ∧
      (∀ x y a b k l, ap_value Q e o x y a → ap_value Q e o y x b →
        K x y k → L x y l → (L k l o ↔ IntrinsicSum Q a b o)) ∧
      rc_count Q e o e ∧
      ∃ d u m p t, IntrinsicSum Q e e t ∧ hs_cube Q e o t d ∧
        RadiusPeak Q e o B d m ∧ NearestContact Q e o B u p ∧
        am_mul Q e o d u e ∧ am_mul Q e o m p e ∧
        K e e d ∧ L e e o ∧ K d o e ∧ L d o e ∧ ¬ SameRow Q e o ∧
        Q d u ∧ ¬ Q o u ∧ ¬ (∀ k, Contact.A Q k u) ∧
        (∀ x y, Q x y ↔ K x y d ∧ L x y o) ∧
        (∀ x y a b, Q x y → K x y a → L x y b →
          SameRow Q a d ∧ SameRow Q b o ∧ K a b e ∧ L a b e) ∧
        ∃ s, IntrinsicSum Q t e s ∧ ∀ i, rc_count Q e o i → ¬ SameRow Q i o →
          ∃ E' x m z p T S F G a b A N U V j l,
            RetentionAfter Q e o K L (SameRow Q o) i E' ∧
            RadiusPeak Q e o E' x m ∧ NearestContact Q e o E' z p ∧
            K x z d ∧ L x z o ∧ (∀ y, ReachedRows Q e o K L y → (L y z o ↔ SameRow Q y x)) ∧
            PeakRatio Q e o K L t s m T ∧ PeakRatio Q e o K L t s p S ∧
            CoupledModes Q e o K L t s m p T S F G a b A N U V ∧ EntropyBand Q e o A N l j ∧
            ∀ g, rc_count Q e o g → ¬ SameRow Q g o →
              ∃ f' H' y n z' v T' S' F' G' a' b' A' N' U' V' j' l',
                IntrinsicSum Q i g f' ∧ RetentionAfter Q e o K L E' g H' ∧
                RetentionAfter Q e o K L (SameRow Q o) f' H' ∧
                RadiusPeak Q e o H' y n ∧ NearestContact Q e o H' z' v ∧
                K y z' d ∧ L y z' o ∧ ¬ L x z' o ∧ ¬ L y z o ∧
                (∀ q, ReachedRows Q e o K L q → (L q z' o ↔ SameRow Q q y)) ∧
                PeakRatio Q e o K L t s n T' ∧ PeakRatio Q e o K L t s v S' ∧
                CoupledModes Q e o K L t s n v T' S' F' G' a' b' A' N' U' V' ∧
                EntropyBand Q e o A' N' l' j' ∧ ro_less Q e o j l' ∧
                ro_less Q e o T T' ∧ ro_less Q e o S' S ∧ ro_less Q e o U U'
    result ∧ hs_member K L result := by
  obtain ⟨pos,dirs⟩ := thermal_direction_iff.mp ⟨given.1,given.2.1⟩
  obtain ⟨unit,all⟩ := thermal_direction_select ⟨pos,dirs,given.2.2⟩
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨K,L,sol,_,common,read⟩ := all e ee
  obtain ⟨o,f,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have ret := thermal_shared_at given.2.1 (ra_origin w)
  refine ⟨o,K,L,ra_origin w,sol,?_⟩
  intro B result
  suffices out : result from ⟨out,(hs_member_rule sol _).mp out⟩
  obtain ⟨d,u,m,p,t,two,cube,top,near,du,mp,kd,lo,back,again,ne,hit,miss,proper,cell,cycle⟩ :=
    thermal_label_cycle w ee k' l' ret
  obtain ⟨s,three⟩ := (an_group w).reversible.toProbeSum.total t e
  refine ⟨thermal_shared_iff.symm.trans thermal_direction_iff,ret,dirs,common,read,?_,
    count_one w,d,u,m,p,t,two,cube,top,near,du,mp,kd,lo,back,again,ne,hit,miss,proper,
    cell,cycle,s,three,fun _ ci ni => thermal_feedback_stages w ee k' l' sol cell two three ci ni⟩
  intro x y a b k l xy yx compact partner
  exact (((thermal_contact_cell w ee k' l').2 k l).1).trans
    (thermal_feedback_skew w ee k' l' xy yx compact partner)

#print axioms thermal_feedback_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
