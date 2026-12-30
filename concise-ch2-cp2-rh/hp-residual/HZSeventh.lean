import HZPower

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

/-- Two signs at this power leave more than a single further mode.
    Compare only sums of units for the count obstruction. -/
theorem hz_three (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (qq : IntrinsicSum Q q q b) (be : IntrinsicSum Q b e a)
    (aa : IntrinsicSum Q a a c) (kn : SameRow Q k n) : ¬ IntrinsicSum Q k e c := by
  intro ke
  have grp := an_group w
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨l,el⟩ := grp.reversible.toProbeSum.total e a
  obtain ⟨j,ql⟩ := grp.reversible.toProbeSum.total q l
  have bl := raq_medial w be (zero a).1 (zero b).2 el aa
  have qj := raq_medial w qq (zero l).1 (zero q).2 ql bl
  have cq := grp.single ((ag_rows w kn am_refl am_refl).mp ke) (an_swap w en)
  have jo := grp.cancel qj (zero q).2 cq
  have ce := count_one w
  have cn := rc_succ ce two
  have three := rc_succ cn (an_swap w en)
  have seven := rc_succ (count_add w three three qq) be
  have eight := count_add w ce seven el
  have qo := (ro_proper w (roc_nonnegative w three) (roc_nonnegative w eight)
    ((ag_rows w am_refl am_refl jo).mp ql)).1
  exact am_one_live w (ro_proper w (ro_unit w).1 (roc_nonnegative w cn)
    ((ag_rows w am_refl am_refl qo).mp en)).1

/-- Read the residual mass directly on the generated orbit. Its first
    successor cannot be a scalar multiple of its seed, even when tested
    only within that orbit's determined family. -/
def HZFurther (Q : X → X → Prop) (e o : X) {α : Type}
    (F : (α → X → Prop) → X → Prop) (R : (α → X) → (α → X) → Prop)
    (N : (X × (α → X)) × (X × (α → X))) (S : X → Prop) (a b : X) : Prop :=
  ∃ g T V, HZCut Q e o F R N S N T ∧ HTPair Q e o F T T g ∧ HTPair Q e o F T N g ∧
    am_mul Q e o a g b ∧ ¬ SameRow Q g o ∧ HMAction Q e o F R (HMCore Q e o F R T) T V ∧
    ∀ h, ¬ (∀ Y, HMCore Q e o F R T Y → HMRead Q e o F h T V Y)

theorem hz_further (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (qq : IntrinsicSum Q q q b) (be : IntrinsicSum Q b e a)
    (aa : IntrinsicSum Q a a c) (kn : SameRow Q k n)
    (mass : HZMass Q e o I F R N S G k c) : HZFurther Q e o F R N S a b := by
  obtain ⟨proj,_,_,g,l,_,_,_,_,_,cg,kl,test,⟨T,cut⟩,all⟩ := mass
  obtain ⟨_,tn,tt,one⟩ := all T cut
  obtain ⟨V,act,_⟩ := (proj.2.2 T cut).2.2.1 T (hm_seed_core cut.2.1)
  have grp := an_group w
  have ce := count_one w
  have three := rc_succ (rc_succ ce two) (an_swap w en)
  have seven := rc_succ (count_add w three three qq) be
  obtain ⟨y,ag,_⟩ := am_total w (am_star_axis w (rc_self w seven)) g
  obtain ⟨d,bb⟩ := grp.reversible.toProbeSum.total b b
  have nd := raq_medial w (an_swap w be) (an_swap w be) two bb aa
  have ld := grp.cancel ((ag_rows w kn am_refl am_refl).mp kl) nd am_refl
  have yb := ri_half_unique w (ad_right w grp aa ag ag cg) bb ld
  have live : ¬ SameRow Q g o := by
    intro go
    have nc := am_trans (am_rev kn) (test.mp go)
    have ae := ri_half_unique w aa two (am_rev nc)
    have bo := grp.cancel (an_swap w be)
      (grp.reversible.toProbeSum.zero (ra_origin w) e).2 ae
    have qo := (ro_proper w (roc_nonnegative w three) (roc_nonnegative w three)
      ((ag_rows w am_refl am_refl bo).mp qq)).1
    exact am_one_live w (ro_proper w (ro_unit w).1 (roc_nonnegative w (rc_succ ce two))
      ((ag_rows w am_refl am_refl qo).mp en)).1
  exact ⟨g,T,V,cut,tt,tn,am_move w ag am_refl am_refl yb,live,act,
    fun h prop => hz_three w two en qq be aa kn (one h V ⟨act,⟨g,tt,live⟩,prop⟩)⟩

#print axioms hz_three
#print axioms HZFurther
#print axioms hz_further
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
