import HYCount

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
variable {N U V W B C E Y Z : (X × (α → X)) × (X × (α → X))}
variable {A A' B' : X × (α → X)}
variable {S : X → Prop} {G : (X → X → Prop) → X → Prop}

/-- Once the sum reproduces the unit there can be no eigenvalue
    apart from every member. This conclusion needs no decidability. -/
theorem hy_exhausted (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (seed : HOSpace Q e o F R N) (sum : IndexSum Q o S G)
    (whole : HYSum Q e o F R N G W) (same : HKSame Q e o I W N)
    (ev : HMEigen Q e o F R (HMCore Q e o F R N) h U V) :
    ¬ (∀ g, S g → ¬ SameRow Q g h) := by
  intro diff
  obtain ⟨_,_,_,_,_,un,_,nu,_⟩ := hm_simple w idx seed ev ev
  obtain ⟨_,uu,live⟩ := ev.2.1
  obtain ⟨B,r,part,_,bn,pos,_⟩ :=
    hw_measure w idx (ho_valid seed) (ho_valid ev.1.1.1) un nu uu live
  have wb := hy_away w idx sum whole diff ev part
  obtain ⟨_,nb⟩ := ht_pair_total w idx (ho_valid seed) part.1
  exact pos.2 ((aq_star_zero w (ht_pair_star w idx nb bn)).mpr
    (am_rev (hk_pair_change w idx same wb nb)))

/-- The square of the remaining gap and the exact count of distinct
    signed values agree after applying the same multiplier. -/
theorem hy_balance (w : rw_marked Q e o f M D P) (nd : ¬ SameRow Q d o)
    (dm : am_mul Q e o d m k) (mg : IntrinsicSum Q m g e) :
    ∃ b, am_mul Q e o d g b ∧ IntrinsicSum Q k b d ∧ (SameRow Q g o ↔ SameRow Q k d) := by
  have rd := ad_axis w dm
  obtain ⟨b,dg,_⟩ := am_total w rd g
  have kb := ag_distrib w mg dm dg (am_one_right w rd)
  refine ⟨b,dg,kb,fun go => (rc_add_zero w ((am_zero w dg).mpr (.inr go))).mp kb,?_⟩
  intro kd
  have bo := (an_group w).cancel kb
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) k).2 (am_rev kd)
  exact ((am_zero w dg).mp bo).resolve_left nd

def HYAccount (Q : X → X → Prop) (e o : X) {α : Type} (I : α → Prop)
    (F : (α → X → Prop) → X → Prop) (R : (α → X) → (α → X) → Prop)
    (N : (X × (α → X)) × (X × (α → X))) (S : X → Prop)
    (G : (X → X → Prop) → X → Prop) (k d : X) : Prop :=
  rc_count Q e o k ∧ ∃ W m g b, HYSum Q e o F R N G W ∧
    (∀ Y, HYSum Q e o F R N G Y → HKSame Q e o I Y W) ∧
    HTPair Q e o F W W m ∧ HTPair Q e o F W N m ∧ am_mul Q e o d m k ∧
    IntrinsicSum Q m g e ∧ ro_real_square Q e o g ∧ am_mul Q e o d g b ∧
    IntrinsicSum Q k b d ∧ (SameRow Q g o ↔ HKSame Q e o I W N) ∧
    (HKSame Q e o I W N ↔ SameRow Q k d) ∧
    (∀ r, am_mul Q e o d r k ↔ SameRow Q r m) ∧
    (SameRow Q k d → ∀ h U V, HMEigen Q e o F R (HMCore Q e o F R N) h U V →
      ¬ (∀ j, S j → ¬ SameRow Q j h))

theorem hy_account (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (choose : HYChoose I X) (seed : HOSpace Q e o F R N) (nn : HTPair Q e o F N N e)
    (rd : Aligned Q e d) (nd : ¬ SameRow Q d o)
    (list : HYList Q e o S G k)
    (entries : ∀ h, S h → ∃ U V s r, HWShare Q e o I F R N U V h s ∧
      IntrinsicSum Q r r s ∧ am_mul Q e o d r e) :
    HYAccount Q e o I F R N S G k d := by
  obtain ⟨ck,W,m,whole,ww,wn,dm⟩ := hy_count w idx choose seed rd list entries
  obtain ⟨g,mg,pg,test⟩ := hw_gap w idx nn wn ww
  obtain ⟨b,dg,kb,eq⟩ := hy_balance w nd dm mg
  have iff' := test.symm.trans eq
  refine ⟨ck,W,m,g,b,whole,fun _ alt => hy_unique w idx alt whole,
    ww,wn,dm,mg,pg,dg,kb,test,iff',?_,fun kd _ _ _ =>
      hy_exhausted w idx seed list.1 whole (iff'.mpr kd)⟩
  exact fun _ => ⟨fun dr => (am_cancel w nd dr dm).mpr am_refl,
    fun same => am_move w dm am_refl (am_rev same) am_refl⟩

#print axioms hy_exhausted
#print axioms hy_balance
#print axioms HYAccount
#print axioms hy_account
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
