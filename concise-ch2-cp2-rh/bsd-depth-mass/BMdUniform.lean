import BMdPay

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

/-- The signed layer is unchanged. Only the absolute growth is tested here. -/
def BMdGrowth (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (k : X) : Prop :=
  BMdPeaks Q e o G k ∧ ¬ BSzFlat Q e o (BSmSize Q e o G) ∧
    ¬ BOThin Q e o (BSmSize Q e o G)

/-- Choose one scale for all these layers and for their restrictions.
    No smallness hypothesis is needed. -/
theorem bmd_uniform (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (hb : rc_count Q e o b) (nb : ¬ SameRow Q b o) (hE : rc_count Q e o E) :
    ∃ k, rc_count Q e o k ∧ ¬ SameRow Q k o ∧
      ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G → Within Q e o i E →
        BMdGrowth Q e o G k ∧ BMdGrowth Q e o (BSpRough Q e o b G) k := by
  obtain ⟨s,hs,ns,all⟩ := bmd_family w hA hB mask nh hb nb hE
  obtain ⟨p,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have hp := rc_succ (count_one w) two
  have np := ri_two_live w two
  obtain ⟨q,hq,four⟩ := cd_mul w hp hp
  obtain ⟨g,hg,qs⟩ := cd_mul w hq hs
  obtain ⟨k,hk,qg⟩ := cd_mul w hq hg
  have nq := aq_live w four np np
  refine ⟨k,hk,aq_live w qg nq (aq_live w qs nq ns),?_⟩
  intro i G path iE
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  obtain ⟨original,restricted⟩ := all i G path iE
  exact ⟨bmd_peaks w data hs ns original two four qs qg,
    bmd_peaks w (bsp_rough_data w data hb nb) hs ns restricted two four qs qg⟩

/-- Keep both readings and both loss bounds at a common scale.
    Each layer can reach that scale at its own late endpoints. -/
theorem bmd_common (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (hb : rc_count Q e o b) (nb : ¬ SameRow Q b o) (hE : rc_count Q e o E) :
    ∃ k t p, rc_count Q e o k ∧ ¬ SameRow Q k o ∧
      rc_count Q e o t ∧ ¬ SameRow Q t o ∧ IntrinsicSum Q e e p ∧
      ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G → Within Q e o i E →
        BMdGrowth Q e o G k ∧ BMdGrowth Q e o (BSpRough Q e o b G) k ∧
        (BOThin Q e o G → BClOften Q e o G t p ∧
          BClOften Q e o (BSpRough Q e o b G) t p) := by
  obtain ⟨k,hk,nk,all⟩ := bmd_uniform w hA hB mask nh hb nb hE
  obtain ⟨p,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have hp := rc_succ (count_one w) two
  have np := ri_two_live w two
  obtain ⟨q,hq,four⟩ := cd_mul w hp hp
  obtain ⟨g,hg,qk⟩ := cd_mul w hq hk
  obtain ⟨t,ht,gp⟩ := cd_mul w hg hp
  refine ⟨k,t,p,hk,nk,ht,aq_live w gp (aq_live w qk (aq_live w four np np) nk) np,two,?_⟩
  intro i G path iE
  obtain ⟨left,right⟩ := all i G path iE
  refine ⟨left,right,?_⟩
  intro thin
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have out := bsp_rough_data w data hb nb
  have same : BOAgree Q e o (BSpRough Q e o b G) (BSpRough Q e o b G) :=
    fun n _ _ hn nn => out.2.2 n n _ _ hn nn am_refl
  have fades := (bsl_layer w hA hB mask path hb nb (j := o)).mpr ⟨G,bo_begin am_refl,thin⟩
  have keep := (bo_replace w out out same (bo_begin (n := o) am_refl) am_refl).mp fades
  exact ⟨bmd_thin w data hk nk two four qk gp left.1 thin,
    bmd_thin w out hk nk two four qk gp right.1 keep⟩

#print axioms BMdGrowth
#print axioms bmd_uniform
#print axioms bmd_common
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
