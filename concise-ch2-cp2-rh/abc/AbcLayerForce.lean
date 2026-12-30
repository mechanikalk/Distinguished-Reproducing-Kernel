import AbcLayerSequence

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
variable {A B C E F H I J K L R S T U V W Y Z : X}

/-- At exponent E, the chosen degree is 2^(3E+1). One product
    works simultaneously at every later power of two, including
    any degree chosen after seeing the product. -/
def AbcLayerForce (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ d E, IntrinsicSum Q e e d → rc_count Q e o E →
    ∃ L I T P', IntrinsicSum Q E E L ∧ IntrinsicSum Q E L I ∧
      IntrinsicSum Q I e T ∧ rpow_at Q e o d T P' ∧
      ∀ k, rc_count Q e o k → (¬ SameRow Q k o) →
        ∃ l K, IntrinsicSum Q k e l ∧ am_mul Q e o P' l K ∧
          rc_count Q e o K ∧ (¬ SameRow Q K o) ∧
          ∀ V h, rc_count Q e o h → AbcRayScale Q e o d K V h →
            ∀ c, AbcEarlyHeight Q e o k c →
              ∃ Y B H, rc_count Q e o Y ∧ Within Q e o c Y ∧ rpow_at Q e o Y E H ∧
                rc_count Q e o B ∧ (¬ SameRow Q B o) ∧ Smaller Q e o H B ∧
                (∀ a, rc_count Q e o a → CountDvd Q e o a B → CongruentCount Q e o V a e) ∧
                AbcLayerSequence Q e o d h Y B

theorem abc_layer_force (w : rw_marked Q e o f M D P) : AbcLayerForce Q e o := by
  intro d E two hE
  obtain ⟨L,I,T,P',EE,EL,IT,PT,out⟩ := abc_ray_product w two hE
  refine ⟨L,I,T,P',EE,EL,IT,PT,?_⟩
  intro k hk nk
  obtain ⟨l,K,kl,pl,hK,nK,send⟩ := out k hk nk
  refine ⟨l,K,kl,pl,hK,nK,?_⟩
  intro V h hh scale c pick
  obtain ⟨J,u,Y,H,B,hJ,nJ,Jh,hY,cY,YH,hB,nB,HB,all,prod⟩ := send V h hh scale c pick
  exact ⟨Y,B,H,hY,cY,YH,hB,nB,HB,all,abc_layer_sequence w two hJ nJ hh Jh hB nB hY prod⟩

#print axioms AbcLayerForce
#print axioms abc_layer_force
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
