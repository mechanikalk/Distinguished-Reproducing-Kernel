import HBLine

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
variable {N U V W B C D₁ E Y Z T L A₀ A₁ X₀ X₁ : (X × (α → X)) × (X × (α → X))}
variable {A A' B' : X × (α → X)}
variable {D₀ E₀ : X → X → Prop}
variable {S : X → Prop} {G : (X → X → Prop) → X → Prop}

variable {T₁ T₂ T₃ : X → X → X → Prop}
variable {J₀ : X → X → Prop}

/-- A measured table at one signed value. Keep the original projection,
    the reading against the midpoint and the raw pairs of observers.
    No prime, count, weight formula or transfer law enters. -/
def HBView (Q : X → X → Prop) (e o h r : X) (T₁ : X → X → X → Prop) : Prop :=
  ∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
    (R : (α → X) → (α → X) → Prop) (N U V W : (X × (α → X)) × (X × (α → X))),
    IndexSum Q o I F ∧ HOSpace Q e o F R N ∧
    HMEigen Q e o F R (HMCore Q e o F R N) h U V ∧
    HWPart Q e o F N U W ∧ HTPair Q e o F W N r ∧ T₁ = HBGram Q e o F R N h

theorem hb_positive (w : rw_marked Q e o f M D P)
    (one : HBView Q e o h r T₁) : ro_positive Q e o r := by
  obtain ⟨_,_,_,_,_,_,_,_,idx,seed,ev,part,wn,_⟩ := one
  have ru := ho_valid ev.1.1.1
  have rn := ho_valid seed
  obtain ⟨_,un⟩ := ht_pair_total w idx ru rn
  obtain ⟨_,ww⟩ := ht_pair_total w idx part.1 part.1
  have read := (hw_read w idx rn ru un (hm_detect w idx ev un) part ww).1
  exact (hw_read w idx rn ru un (hm_detect w idx ev un) part
    (hw_rows w ww (hm_pair_single w idx read wn))).2.1

theorem hb_total (w : rw_marked Q e o f M D P)
    (one : HBView Q e o h r T₁) (rx : Aligned Q e x) (ry : Aligned Q e y) :
    ∃ m, T₁ x y m := by
  obtain ⟨_,_,_,_,_,_,_,_,idx,seed,ev,_,_,rfl⟩ := one
  obtain ⟨B,cb,sb,bn⟩ := ha_find w idx seed ev rx
  obtain ⟨C,cc,sc,cn⟩ := ha_find w idx seed ev ry
  obtain ⟨m,bc⟩ := ht_pair_total w idx (ho_valid cb.1) (ho_valid cc.1)
  exact ⟨m,B,C,⟨cb,sb,bn⟩,⟨cc,sc,cn⟩,bc⟩

theorem hb_value (w : rw_marked Q e o f M D P)
    (one : HBView Q e o h r T₁) (obs : T₁ x y m) (star : am_star Q e o y z) :
    Aligned Q e m ∧ ∃ t, am_mul Q e o x z t ∧ am_mul Q e o r m t := by
  obtain ⟨_,_,_,_,_,_,_,_,idx,seed,ev,part,wn,rfl⟩ := one
  obtain ⟨_,_,left,right,bc⟩ := obs
  exact ⟨ht_pair_axis w idx bc,hb_pair w idx seed ev part wn left right bc star⟩

/-- Equality at the midpoint determines both observed slots at every
    active position. Names of entire tables may still differ. -/
theorem hb_unique (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F) (seed : HOSpace Q e o F R N)
    (ev : HMEigen Q e o F R (HMCore Q e o F R N) h U V)
    (left : HBLine Q e o F R N h B x) (right : HBLine Q e o F R N h C y)
    (xy : SameRow Q x y) : HKSame Q e o I B C := by
  obtain ⟨a,all⟩ := ha_force w idx seed ev left.2.1
  obtain ⟨b,other⟩ := ha_force w idx seed ev right.2.1
  have ru := ho_valid ev.1.1.1
  have rb := ho_valid left.1.1
  have rc := ho_valid right.1.1
  obtain ⟨_,un⟩ := ht_pair_total w idx ru (ho_valid seed)
  have ab := ho_cancel w (hm_detect w idx ev un)
    (am_move w (all _ (hm_seed_core seed) _ _ un left.2.2) am_refl am_refl xy)
    (other _ (hm_seed_core seed) _ _ un right.2.2)
  obtain ⟨_,ub⟩ := ht_pair_total w idx ru rb
  obtain ⟨_,uc⟩ := ht_pair_total w idx ru rc
  obtain ⟨_,bb⟩ := ht_pair_total w idx rb rb
  obtain ⟨_,cc⟩ := ht_pair_total w idx rc rc
  obtain ⟨_,bc⟩ := ht_pair_total w idx rb rc
  obtain ⟨_,cb⟩ := ht_pair_total w idx rc rb
  exact hm_two_tests w idx bb cc bc cb
    (am_congr w (all _ left.1 _ _ ub bb) (other _ left.1 _ _ ub cb) ab am_refl)
    (am_congr w (other _ right.1 _ _ uc cc) (all _ right.1 _ _ uc bc) (am_rev ab) am_refl)

#print axioms HBView
#print axioms hb_positive
#print axioms hb_total
#print axioms hb_value
#print axioms hb_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
