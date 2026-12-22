import AbcLateRow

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

theorem abc_late_scale (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (scale : AbcRayScale Q e o d K V h) :
    rc_count Q e o V ∧ (¬ SameRow Q V o) ∧ Within Q e o d V := by
  obtain ⟨_,_,_,_,_,dt,dp,dq,_⟩ := scale
  have pd := abc_leg_two_prime w two
  have hq := count_mul w pd.1 (abc_power_count w pd.1 dt) dp
  have nV := aq_live w dq pd.2.1 (aq_live w dp pd.2.1 (abc_power_live w pd.1 pd.2.1 dt))
  exact ⟨count_mul w pd.1 hq dq,nV,divisor_within w pd.1 nV ⟨_,hq,dq⟩⟩

/-- Every selected height forces the actual finite row to exceed
    the requested power somewhere at or beyond that height. -/
def AbcLateForce (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ d E, IntrinsicSum Q e e d → rc_count Q e o E →
    ∃ L I T P', IntrinsicSum Q E E L ∧ IntrinsicSum Q E L I ∧
      IntrinsicSum Q I e T ∧ rpow_at Q e o d T P' ∧
      ∀ k, rc_count Q e o k → (¬ SameRow Q k o) →
        ∃ l K, IntrinsicSum Q k e l ∧ am_mul Q e o P' l K ∧
          rc_count Q e o K ∧ (¬ SameRow Q K o) ∧
          ∀ V h, rc_count Q e o h → AbcRayScale Q e o d K V h →
            ∀ c, AbcEarlyHeight Q e o k c →
              ∃ Y z H, rc_count Q e o Y ∧ Within Q e o c Y ∧ AbcLateRow Q e o d h V Y z ∧
                rpow_at Q e o Y E H ∧ Smaller Q e o H z

theorem abc_late_force (w : rw_marked Q e o f M D P) : AbcLateForce Q e o := by
  intro d E two hE
  obtain ⟨L,I,T,P',EE,EL,IT,PT,out⟩ := abc_layer_force w d E two hE
  refine ⟨L,I,T,P',EE,EL,IT,PT,?_⟩
  intro k hk nk
  obtain ⟨l,K,kl,pl,hK,nK,send⟩ := out k hk nk
  refine ⟨l,K,kl,pl,hK,nK,?_⟩
  intro V h hh scale c pick
  obtain ⟨hV,nV,dV⟩ := abc_late_scale w two scale
  obtain ⟨Y,B,H,hY,cY,YH,hB,nB,HB,all,seq⟩ := send V h hh scale c pick
  obtain ⟨_,_,_,_,_,_,_,point,_⟩ := (abc_common_height w).mp pick
  obtain ⟨hc,nc,_⟩ := abc_positive w point
  have nY : ¬ SameRow Q Y o := by
    obtain ⟨g,hg,cg⟩ := cY
    exact abc_add_live w hc hg nc cg
  obtain ⟨z,row,_⟩ := abc_late_row w two hh hV nV dV hY nY
  have bz := (abc_late_exact w two hh hV nV dV hY nY row hB nB).mpr
    ⟨fun p hp => all p hp.1,seq⟩
  have le := divisor_within w hB row.2.1 bz
  exact ⟨Y,z,H,hY,cY,row,YH,(abc_order w row.1 (abc_power_count w hY YH)).resolve_left
    (fun zH => read_no_back w HB (within_trans w le zH))⟩

#print axioms abc_late_scale
#print axioms AbcLateForce
#print axioms abc_late_force
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
