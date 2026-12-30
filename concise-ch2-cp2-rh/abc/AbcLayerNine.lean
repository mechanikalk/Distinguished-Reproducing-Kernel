import AbcLayerSize
import AbcLayerForce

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

/-- A nonempty example at every requested exponent and every
    permitted modulus. All levels use the same B. Its radical
    length exceeds the chosen exponent. -/
def AbcLayerNine (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ E, rc_count Q e o E →
    ∃ d K, IntrinsicSum Q e e d ∧ rc_count Q e o K ∧ (¬ SameRow Q K o) ∧
      ∀ V h, rc_count Q e o h → AbcRayScale Q e o d K V h →
        ∃ Y B H r t z, rc_count Q e o Y ∧ rc_count Q e o B ∧ (¬ SameRow Q B o) ∧
          rpow_at Q e o Y E H ∧ Smaller Q e o H B ∧ AbcRadical Q e o B r ∧
          CountLength Q e o r t ∧ Smaller Q e o E t ∧ am_mul Q e o t V z ∧ Smaller Q e o z Y ∧
          (∀ a, rc_count Q e o a → CountDvd Q e o a B → CongruentCount Q e o V a e) ∧
          AbcLayerSequence Q e o d h Y B

theorem abc_layer_nine (w : rw_marked Q e o f M D P) : AbcLayerNine Q e o := by
  intro E hE
  obtain ⟨d,_,g,k,c,two,_,four,five,_,nine⟩ := abc_column_seed w
  have hd := rc_succ (count_one w) two
  have hg := count_mul w hd hd four
  obtain ⟨_,_,_,_,_,_,_,_,force⟩ := abc_layer_force w d E two hE
  obtain ⟨_,K,_,_,hK,nK,send⟩ := force k (rc_succ hg five) (roc_live w hg five)
  refine ⟨d,K,two,hK,nK,?_⟩
  intro V h hh scale
  obtain ⟨Y,B,H,hY,cY,YH,hB,nB,HB,all,seq⟩ := send V h hh scale c nine
  obtain ⟨_,_,_,_,_,dt,dp,dq,_⟩ := scale
  have hV := count_mul w hd (count_mul w hd (abc_power_count w hd dt) dp) dq
  obtain ⟨_,_,_,_,_,_,_,point,_⟩ := (abc_common_height w).mp nine
  have eY := (abc_order w hY (count_one w)).resolve_left (fun Ye =>
    read_no_back w (abc_first_above w point) (within_trans w cY Ye))
  have nY : ¬ SameRow Q Y o := fun yo => read_no_back w eY
    ⟨e,count_one w,an_swap w ((rc_add_zero w yo).mpr am_refl)⟩
  obtain ⟨_,r,t,u,z,rad,len,Yt,tV,Bu,zY⟩ := abc_layer_size w d h V Y B two hh hV hY nY hB nB seq
    (fun p hp => all p hp.1)
  have Et := (abc_order w (tally_output w (length_weight w) len) hE).resolve_left (fun tE =>
    read_no_back w HB (within_trans w Bu ((abc_index_order w hY eY Yt YH).mp tE)))
  exact ⟨Y,B,H,r,t,z,hY,hB,nB,YH,HB,rad,len,Et,tV,zY,all,seq⟩

#print axioms AbcLayerNine
#print axioms abc_layer_nine
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
