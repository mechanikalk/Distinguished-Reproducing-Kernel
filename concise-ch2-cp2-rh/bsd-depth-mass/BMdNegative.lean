import BMdExtract
import BMdUniform

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- A prime outside any finite set with an actual negative entry
    at the tested depth. Retain all the given eventual tests. -/
theorem bmd_negative (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (thin : BOThin Q e o G) {U' : X → Prop} (good : BVOutside Q e o U')
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) :
    ∃ p k d y, CountPrime Q e o p ∧ ¬ CountDvd Q e o p t ∧ ¬ CountDvd Q e o p h ∧
        rpow_at Q e o p k d ∧ ¬ SameRow Q k o ∧ G d y ∧ Smaller Q e o y o ∧ U' p := by
  have hh := ((bu_mask w hA hB).2 h mask).1
  obtain ⟨b,hb,nb,tests⟩ := bv_join w (bv_keep ht nt) (bv_join w (bv_keep hh nh) good)
  have hi := (bo_layer w (bu_reading w hA hB mask).1 path).1
  obtain ⟨_,_,_,_,_,_,_,_,all⟩ := bmd_common w hA hB mask nh hb nb hi
  have often := ((all i G path (bo_inside w)).2.2 thin).2
  obtain ⟨m,a,x,c,r,u,v,hm,nm,_,loss,mm,tc,_,⟨j,hj,rj⟩,_⟩ := often b hb
  have nc : ¬ SameRow Q c o := by
    intro co
    have uo := (am_zero w tc).mpr (.inr co)
    exact aq_live w mm nm nm (ro_proper w (roc_nonnegative w (count_mul w hm hm mm))
      (roc_nonnegative w hj) ((ag_rows w am_refl am_refl uo).mp rj)).1
  obtain ⟨p,k,d,y,hp,miss,pow,nk,_,dy,neg⟩ :=
    bmd_extract_bound w hA hB mask path hb nb hm nm loss nc
  obtain ⟨pt,ph,pass⟩ := tests p hp miss
  exact ⟨p,k,d,y,hp,pt,ph,pow,nk,dy,neg,pass⟩

#print axioms bmd_negative
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
