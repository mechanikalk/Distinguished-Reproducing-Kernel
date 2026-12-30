import HMOrbit

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d h : X}
variable {α : Type} {I : α → Prop} {F : (α → X → Prop) → X → Prop}
variable {R : (α → X) → (α → X) → Prop}
variable {D₀ : (X × (α → X)) × (X × (α → X)) → Prop}
variable {U V Y : (X × (α → X)) × (X × (α → X))}

/-- Keep the original observed action with both ends in the family. -/
def HMAction (Q : X → X → Prop) (e o : X) {α : Type} (F : (α → X → Prop) → X → Prop)
    (R : (α → X) → (α → X) → Prop) (D₀ : (X × (α → X)) × (X × (α → X)) → Prop)
    (U V : (X × (α → X)) × (X × (α → X))) : Prop :=
  D₀ U ∧ D₀ V ∧ HOAction Q e o F R U V

/-- Test the adjoint within the family, using every retained pair. -/
def HMTest (Q : X → X → Prop) (e o : X) {α : Type} (F : (α → X → Prop) → X → Prop)
    (R : (α → X) → (α → X) → Prop) (D₀ : (X × (α → X)) × (X × (α → X)) → Prop)
    (U V : (X × (α → X)) × (X × (α → X))) : Prop :=
  D₀ U ∧ D₀ V ∧ ∀ W Y, HMAction Q e o F R D₀ W Y → ∀ a b,
    HTPair Q e o F V W a → HTPair Q e o F U Y b → SameRow Q a b

/-- Agreement against the two candidates themselves forces equality
    at every tested place. No difference table needs to be named. -/
theorem hm_two_tests (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (vv : HTPair Q e o F V V a) (yy : HTPair Q e o F Y Y b)
    (vy : HTPair Q e o F V Y c) (yv : HTPair Q e o F Y V d)
    (ad : SameRow Q a d) (bc : SameRow Q b c) : HKSame Q e o I V Y := by
  obtain ⟨_,t,_,diag,cross,gap,_,test⟩ := hk_pair_gap w idx vv yy vy yv
  have grp := an_group w
  have st := grp.single ((ag_rows w ad bc am_refl).mp diag) (an_swap w cross)
  exact test.mp (grp.cancel gap (grp.reversible.toProbeSum.zero (ra_origin w) t).2 st)

/-- An observed family with a continuing action at every input
    supplies both tests needed to recover any adjoint output. -/
theorem hm_self (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (inv : ∀ U, D₀ U → HOSpace Q e o F R U ∧ ∃ V, HOAction Q e o F R U V ∧ D₀ V) :
    HMAction Q e o F R D₀ U V ↔ HMTest Q e o F R D₀ U V := by
  constructor
  · rintro ⟨one,two,act⟩
    exact ⟨one,two,fun W Y wy => (hk_symmetry w idx act).2.2 W Y wy.2.2⟩
  rintro ⟨one,two,test⟩
  obtain ⟨su,Y,uy,dy⟩ := inv U one
  obtain ⟨sv,W,vw,dw⟩ := inv V two
  obtain ⟨sy,Z,yz,dz⟩ := inv Y dy
  have act := (hk_symmetry w idx uy).2.2
  obtain ⟨a,yy⟩ := ht_pair_total w idx (ho_valid sy) (ho_valid sy)
  obtain ⟨b,vv⟩ := ht_pair_total w idx (ho_valid sv) (ho_valid sv)
  obtain ⟨c,yv⟩ := ht_pair_total w idx (ho_valid sy) (ho_valid sv)
  obtain ⟨d,vy⟩ := ht_pair_total w idx (ho_valid sv) (ho_valid sy)
  obtain ⟨p,uz⟩ := ht_pair_total w idx (ho_valid su) (ho_valid yz.2.1)
  obtain ⟨q,uw⟩ := ht_pair_total w idx (ho_valid su) (ho_valid vw.2.1)
  have ad := am_trans (act Y Z yz a p yy uz) (am_rev (test Y Z ⟨dy,dz,yz⟩ d p vy uz))
  have bc := am_trans (test V W ⟨two,dw,vw⟩ b q vv uw) (am_rev (act V W vw c q yv uw))
  have same := hm_two_tests w idx yy vv yv vy ad bc
  exact ⟨one,two,su,sv,hk_replace w idx uy.2.2 (ho_valid sv) same⟩

/-- Both the action and every test state belong to the family. -/
def HMEigen (Q : X → X → Prop) (e o : X) {α : Type} (F : (α → X → Prop) → X → Prop)
    (R : (α → X) → (α → X) → Prop) (D₀ : (X × (α → X)) × (X × (α → X)) → Prop)
    (h : X) (U V : (X × (α → X)) × (X × (α → X))) : Prop :=
  HMAction Q e o F R D₀ U V ∧ (∃ m, HTPair Q e o F U U m ∧ ¬ SameRow Q m o) ∧
    ∀ W, D₀ W → ∀ a b, HTPair Q e o F U W a → HTPair Q e o F V W b → am_mul Q e o h a b

/-- The input and output alone suffice to compare the output with
    the scaled input. The latter need not already belong to the family. -/
theorem hm_full (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (ev : HMEigen Q e o F R D₀ h U V) : HKEigen Q e o F R h U V := by
  obtain ⟨⟨one,two,act⟩,⟨m,uu,live⟩,test⟩ := ev
  have ru := ho_valid act.1
  have rv := ho_valid act.2.1
  obtain ⟨p,vu⟩ := ht_pair_total w idx rv ru
  have hp := test U one m p uu vu
  have rh := ad_axis w hp
  obtain ⟨a,ha,_⟩ := am_total w rh U.1.1
  obtain ⟨b,hb,_⟩ := am_total w rh U.2.1
  let Y := ((a,U.1.2),(b,U.2.2))
  have ry : HTValid Q e Y := ⟨am_closed w ha ru.1,am_closed w hb ru.2⟩
  obtain ⟨q,yu⟩ := ht_pair_total w idx ry ru
  obtain ⟨r,uv⟩ := ht_pair_total w idx ru rv
  obtain ⟨s,uy⟩ := ht_pair_total w idx ru ry
  obtain ⟨k,vv⟩ := ht_pair_total w idx rv rv
  obtain ⟨l,yy⟩ := ht_pair_total w idx ry ry
  obtain ⟨c,vy⟩ := ht_pair_total w idx rv ry
  obtain ⟨d,yv⟩ := ht_pair_total w idx ry rv
  have pq := am_congr w hp (hk_scale w idx ha hb uu yu) am_refl am_refl
  have rs := am_star_congr w (ht_pair_star w idx vu uv) (ht_pair_star w idx yu uy) pq
  have kd := am_congr w (test V two r k uv vv) (hk_scale w idx ha hb uv yv) am_refl am_refl
  have dl := am_congr w (hk_scale w idx ha hb uv yv) (hk_scale w idx ha hb uy yy) am_refl rs
  have cl := am_star_congr w (ht_pair_star w idx yv vy) (ht_pair_star w idx yy yy) dl
  have same := hm_two_tests w idx vv yy vy yv kd (am_rev cl)
  refine ⟨act,⟨m,uu,live⟩,?_⟩
  intro W seen x y uw vw
  obtain ⟨_,yw⟩ := ht_pair_total w idx ry (ho_valid seen)
  exact am_move w (hk_scale w idx ha hb uw yw) am_refl am_refl
    (am_rev (hk_pair_change w idx same vw yw))

theorem hm_narrow
    (inv : ∀ U, D₀ U → HOSpace Q e o F R U ∧ ∃ V, HOAction Q e o F R U V ∧ D₀ V)
    (one : D₀ U) (two : D₀ V) (ev : HKEigen Q e o F R h U V) :
    HMEigen Q e o F R D₀ h U V :=
  ⟨⟨one,two,ev.1⟩,ev.2.1,fun W dw => ev.2.2 W (inv W dw).1⟩

#print axioms HMAction
#print axioms HMTest
#print axioms hm_two_tests
#print axioms hm_self
#print axioms HMEigen
#print axioms hm_full
#print axioms hm_narrow
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
