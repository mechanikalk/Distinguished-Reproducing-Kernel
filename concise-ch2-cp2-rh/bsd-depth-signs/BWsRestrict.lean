import BWsTogether
import BWsTail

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

/-- Use one fixed finite exclusion for the entire tail. The tests
    are arbitrary eventual properties, and are never assumed of a
    chain that has not been constructed. -/
theorem bws_restrict (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (thin : BOThin Q e o G) {U' : X → Prop} (good : BVOutside Q e o U')
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) :
    ∃ s, rc_count Q e o s ∧ ¬ SameRow Q s o ∧
      (∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p s →
        ¬ CountDvd Q e o p t ∧ ¬ CountDvd Q e o p h ∧ U' p) ∧
      BAUnbounded Q e o (BNpOnly Q e o (BSpRough Q e o s G)) ∧
      BWsTogether Q e o (BUCoeff Q e o A B h) i G s := by
  have data := (bu_reading w hA hB mask).1
  have hh := ((bu_mask w hA hB).2 h mask).1
  have hi := (bo_layer w data path).1
  obtain ⟨k,ik⟩ := (an_group w).reversible.toProbeSum.total i e
  have hk := rc_succ hi ik
  obtain ⟨d,hd,nd,early⟩ := count_common_multiple w hk
  obtain ⟨s,hs,ns,tests⟩ := bv_join w (bv_keep hd nd)
    (bv_join w (bv_keep ht nt) (bv_join w (bv_keep hh nh) good))
  obtain ⟨p,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have mass := (bws_tail w hA hB mask nh path thin two hs ns).2
  refine ⟨s,hs,ns,fun q hq miss => (tests q hq miss).2,mass,
    bws_together w data (bu_start am_refl am_refl) path hs ns ik ?_ mass⟩
  intro q hq miss
  rcases bsp_compare w hk (.inl hq.1) with kq|⟨a,ha,_,qa⟩
  · exact kq
  exact ((tests q hq miss).1 (early q hq.1 hq.2.1 ⟨a,ha,qa⟩)).elim

#print axioms bws_restrict
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
