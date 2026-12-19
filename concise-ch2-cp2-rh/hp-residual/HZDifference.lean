import HYReturn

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
variable {α : Type} {I : α → Prop} {F : (α → X → Prop) → X → Prop}
variable {R : (α → X) → (α → X) → Prop} {φ ρ : α → X}
variable {N U V W B C E Y Z T L A₀ A₁ X₀ X₁ : (X × (α → X)) × (X × (α → X))}
variable {A A' B' : X × (α → X)}
variable {S : X → Prop} {G : (X → X → Prop) → X → Prop}

/-- The left column may be an arbitrary observer. The right column
    belongs to the family, so a sum inside it stays there. -/
theorem hz_add (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (choose : HYChoose I X) (one : HOSpace Q e o F R U) (two : HMCore Q e o F R N V) :
    ∃ Y, HOSpace Q e o F R Y ∧ (HMCore Q e o F R N U → HMCore Q e o F R N Y) ∧ HYPlus Q e o F U V Y := by
  have ru := ho_valid one
  have rv := ho_valid two.1
  obtain ⟨A,ra,left⟩ := hy_read (U:=U.1) (V:=V.1) w idx choose ru.1 rv.1
  obtain ⟨B,rb,right⟩ := hy_read (U:=U.2) (V:=V.2) w idx choose ru.2 rv.2
  have seen : HOSpace Q e o F R (A,B) :=
    ⟨hy_seen_add w idx one.1 two.1.1 ra left,hy_seen_add w idx one.2 two.1.2 rb right⟩
  have plus : HYPlus Q e o F U V (A,B) := by
    rintro Z rz x y z ⟨_,_,u,h,uh⟩ ⟨_,_,v,g,vg⟩ ⟨_,_,i,j,ij⟩
    exact raq_medial w (left _ rz.1 _ _ _ u v i) (right _ rz.2 _ _ _ h g j) uh vg ij
  refine ⟨(A,B),seen,fun core => hm_join_reads (a:=e) w idx core two seen ?_,plus⟩
  exact fun _ rz _ _ _ zu zv zy => ⟨_,am_one_left,
    hy_right w idx ru rv (ho_valid seen) plus (ho_valid rz) zu zv zy⟩


/-- Subtract a determined column by scaling its two existing weights.
    Record the answer by comparing every slot against the old sum. -/
theorem hz_difference (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (choose : HYChoose I X) (one : HOSpace Q e o F R U) (two : HMCore Q e o F R N W) :
    ∃ Y, HOSpace Q e o F R Y ∧ (HMCore Q e o F R N U → HMCore Q e o F R N Y) ∧
      HYPlus Q e o F W Y U := by
  have rw := ho_valid two.1
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  have rn := (an_axis w en).1
  obtain ⟨a,na,_⟩ := am_total w rn W.1.1
  obtain ⟨b,nb,_⟩ := am_total w rn W.2.1
  let C := ((a,W.1.2),(b,W.2.2))
  have rc : HTValid Q e C := ⟨am_closed w na rw.1,am_closed w nb rw.2⟩
  have minus : HMCore Q e o F R N C :=
    hy_keep (a:=n) w idx two rc (fun _ _ _ _ wy cy => hk_scale w idx na nb wy cy)
  obtain ⟨Y,ry,keep,plus⟩ := hz_add w idx choose one minus
  refine ⟨Y,ry,keep,?_⟩
  intro B rb x y z wb yb ub
  obtain ⟨_,cb⟩ := ht_pair_total w idx rc rb
  have inv := ad_right w (an_group w) en am_one_left (hk_scale w idx na nb wb cb) am_zero_left
  exact an_swap w (ro_back w (plus B rb _ _ _ ub cb yb) (an_swap w inv))

#print axioms hz_add
#print axioms hz_difference
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
