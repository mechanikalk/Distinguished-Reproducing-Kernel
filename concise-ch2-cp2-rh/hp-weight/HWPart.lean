import HVReturn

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

/-- A component of N along U must reproduce one scaled column of U
    at every test and agree with N when tested against U itself. -/
def HWPart (Q : X → X → Prop) (e o : X) {α : Type} (F : (α → X → Prop) → X → Prop)
    (N U B : (X × (α → X)) × (X × (α → X))) : Prop :=
  HTValid Q e B ∧ (∃ a, ∀ Y, HTValid Q e Y → HMRead Q e o F a U B Y) ∧
    HMSame Q e o F B N U

def HWWeight (Q : X → X → Prop) (e o : X) {α : Type} (F : (α → X → Prop) → X → Prop)
    (N U : (X × (α → X)) × (X × (α → X))) (r : X) : Prop :=
  ∃ B, HWPart Q e o F N U B ∧ HTPair Q e o F B B r

theorem hw_part (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (rn : HTValid Q e N) (ru : HTValid Q e U)
    (uu : HTPair Q e o F U U m) (live : ¬ SameRow Q m o) :
    ∃ B, HWPart Q e o F N U B := by
  obtain ⟨x,nu⟩ := ht_pair_total w idx rn ru
  obtain ⟨a,ax⟩ := ap_divide w (ht_pair_axis w idx uu) (ht_pair_axis w idx nu) live
  obtain ⟨b,ab,_⟩ := am_total w (ad_axis w ax) U.1.1
  obtain ⟨c,ac,_⟩ := am_total w (ad_axis w ax) U.2.1
  refine ⟨((b,U.1.2),(c,U.2.2)),⟨am_closed w ab ru.1,am_closed w ac ru.2⟩,
    ⟨a,fun _ _ _ _ uy by' => hk_scale w idx ab ac uy by'⟩,?_⟩
  intro y z bu nu'
  exact am_trans (am_congr w (hk_scale w idx ab ac uu bu) ax am_refl am_refl)
    (hm_pair_single w idx nu nu')

/-- Every scaled test of U sees the same result on B and N. -/
theorem hw_test (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (rn : HTValid Q e N) (ru : HTValid Q e U)
    (part : HWPart Q e o F N U B)
    (scaled : ∀ Y, HTValid Q e Y → HMRead Q e o F a U C Y)
    (cb : HTPair Q e o F C B x) (cn : HTPair Q e o F C N y) : SameRow Q x y := by
  obtain ⟨_,ub⟩ := ht_pair_total w idx ru part.1
  obtain ⟨_,un⟩ := ht_pair_total w idx ru rn
  obtain ⟨_,bu⟩ := ht_pair_total w idx part.1 ru
  obtain ⟨_,nu⟩ := ht_pair_total w idx rn ru
  have same := am_star_congr w (ht_pair_star w idx bu ub) (ht_pair_star w idx nu un)
    (part.2.2 _ _ bu nu)
  exact am_congr w (scaled _ part.1 _ _ ub cb) (scaled _ rn _ _ un cn) am_refl same

theorem hw_same (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (rn : HTValid Q e N) (ru : HTValid Q e U)
    (p₁ : HWPart Q e o F N U B) (p₂ : HWPart Q e o F N U C) :
    HKSame Q e o I B C := by
  obtain ⟨a,left⟩ := p₁.2.1
  obtain ⟨b,right⟩ := p₂.2.1
  obtain ⟨_,bb⟩ := ht_pair_total w idx p₁.1 p₁.1
  obtain ⟨_,cc⟩ := ht_pair_total w idx p₂.1 p₂.1
  obtain ⟨_,bc⟩ := ht_pair_total w idx p₁.1 p₂.1
  obtain ⟨_,cb⟩ := ht_pair_total w idx p₂.1 p₁.1
  obtain ⟨_,bn⟩ := ht_pair_total w idx p₁.1 rn
  obtain ⟨_,cn⟩ := ht_pair_total w idx p₂.1 rn
  have one := am_trans (hw_test w idx rn ru p₁ left bb bn)
    (am_rev (hw_test w idx rn ru p₂ left bc bn))
  have two := am_trans (hw_test w idx rn ru p₂ right cc cn)
    (am_rev (hw_test w idx rn ru p₁ right cb cn))
  exact hm_two_tests w idx bb cc bc cb
    (am_star_congr w (ht_pair_star w idx bb bb) (ht_pair_star w idx bc cb) one)
    (am_star_congr w (ht_pair_star w idx cc cc) (ht_pair_star w idx cb bc) two)

#print axioms HWPart
#print axioms HWWeight
#print axioms hw_part
#print axioms hw_test
#print axioms hw_same
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
