import HWBalance
import HWMeasure
import HWExchange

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
variable {R : (α → X) → (α → X) → Prop}
variable {U V Y Z N B C : (X × (α → X)) × (X × (α → X))}

/-- Each observed representative at h picks out the same component.
    The last clause tests against all other signed components. -/
def HWShare (Q : X → X → Prop) (e o : X) {α : Type} (I : α → Prop)
    (F : (α → X → Prop) → X → Prop) (R : (α → X) → (α → X) → Prop)
    (N U V : (X × (α → X)) × (X × (α → X))) (h s : X) : Prop :=
  HMEigen Q e o F R (HMCore Q e o F R N) h U V ∧
    ∃ r B, ro_positive Q e o r ∧ IntrinsicSum Q r r s ∧ HWPart Q e o F N U B ∧
      HTPair Q e o F B B r ∧ HTPair Q e o F B N r ∧
      (∀ Y Z, HMEigen Q e o F R (HMCore Q e o F R N) h Y Z →
        HWPart Q e o F N Y B ∧
        (∀ C, HWPart Q e o F N Y C → HKSame Q e o I C B) ∧
        ∀ u, HWWeight Q e o F N Y u ↔ IntrinsicSum Q u u s) ∧
      ∀ g Y Z C a, HMEigen Q e o F R (HMCore Q e o F R N) g Y Z → ¬ SameRow Q h g →
        HWPart Q e o F N Y C → HTPair Q e o F B C a → SameRow Q a o

/-- When t times s is the initial reading, test each proposed
    component by the arithmetic of the two diagonal masses. -/
theorem hw_twice (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (rn : HTValid Q e N) (ev : HTEigen Q e o F R h U V) (nh : ¬ SameRow Q h o)
    (un : HTPair Q e o F U N x) (nx : ¬ SameRow Q x o)
    (left : HTRead Q e o F U.1 U.1 m) (tx : ap_value Q e o t x m)
    (ts : am_mul Q e o t s x) (nt : ¬ SameRow Q t o)
    (value : HWWeight Q e o F N U r) : IntrinsicSum Q r r s := by
  have ru := (ht_symmetric w idx ev.1).1
  obtain ⟨l,right⟩ := ht_read_total (A:=U.2) (B:=U.2) w idx ru.2 ru.2
  have ml := hw_balance w idx ev nh left right
  obtain ⟨n,mm⟩ := (an_group w).reversible.toProbeSum.total m m
  have uu : HTPair Q e o F U U n :=
    ⟨m,l,left,right,(ag_rows w am_refl ml am_refl).mp mm⟩
  have rt := ad_axis w ts
  obtain ⟨d,rd,tt,_⟩ := ah_sum w rt rt
  have dr := hw_rule w idx rn ru un nx uu rd (ap_add w tx tx tt mm) value
  obtain ⟨a,tr,_⟩ := am_total w rt r
  obtain ⟨b,rr⟩ := (an_group w).reversible.toProbeSum.total r r
  obtain ⟨y,tb,_⟩ := am_total w rt b
  have yx := (an_group w).single (ag_distrib w rr tr tr tb)
    (ad_right w (an_group w) tt tr tr dr)
  exact (ag_rows w am_refl am_refl ((am_cancel w nt tb ts).mpr yx)).mp rr

theorem hw_share (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (seed : HOSpace Q e o F R N)
    (ev : HMEigen Q e o F R (HMCore Q e o F R N) h U V) (nh : ¬ SameRow Q h o)
    (un : HTPair Q e o F U N x) (nx : ¬ SameRow Q x o)
    (left : HTRead Q e o F U.1 U.1 m) (tx : ap_value Q e o t x m)
    (ts : am_mul Q e o t s x) (nt : ¬ SameRow Q t o) :
    HWShare Q e o I F R N U V h s := by
  have full := (hk_full w idx (hm_full w idx ev)).1
  have ru := ho_valid ev.1.1.1
  obtain ⟨n,uu,live⟩ := ev.2.1
  obtain ⟨B,r,part,bb,bn,pos,unique⟩ := hw_measure w idx (ho_valid seed) ru un nx uu live
  have twice : ∀ u, HWWeight Q e o F N U u → IntrinsicSum Q u u s :=
    fun _ => hw_twice w idx (ho_valid seed) full nh un nx left tx ts nt
  have rr := twice r ⟨B,part,bb⟩
  refine ⟨ev,r,B,pos,rr,part,bb,bn,?_,?_⟩
  · intro Y Z other
    have hit := hw_exchange w idx seed ev other part
    refine ⟨hit,fun _ cand => unique _ (hw_exchange w idx seed other ev cand),?_⟩
    intro u
    constructor
    · rintro ⟨C,cand,cc⟩
      exact twice u ⟨C,hw_exchange w idx seed other ev cand,cc⟩
    intro eq
    exact ⟨B,hit,hw_rows w bb (ri_half_unique w rr eq am_refl)⟩
  intro g Y Z C a other diff cand pair
  exact hw_orthogonal w idx full (hk_full w idx (hm_full w idx other)).1 diff part cand pair

#print axioms HWShare
#print axioms hw_twice
#print axioms hw_share
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
