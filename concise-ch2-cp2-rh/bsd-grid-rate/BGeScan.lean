import BGeWalk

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

/-- The unit survives every exclusion, so the full period has
    a positive count of surviving positions. -/
theorem bge_scan (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (scan : BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o t x) :
    rc_count Q e o x ∧ ¬ SameRow Q x o := by
  have he := count_one w
  have unit := bo_initial w (cd_zero w he am_refl)
    (bsp_rough_one w ht nt (show BAOnes Q e e e from am_refl))
  obtain ⟨d,hd,ed⟩ := (bds_mono w ht nt he ht (be_pos w ht nt) unit scan).2
  exact ⟨count_add w he hd ed,roc_live w hd (an_swap w ed)⟩

theorem bge_scan_one (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (scan : BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o t x)
    (te : SameRow Q t e) : SameRow Q x e := by
  have unit := bo_initial w (cd_zero w (count_one w) am_refl)
    (bsp_rough_one w ht nt (show BAOnes Q e e e from am_refl))
  exact (bo_sum_data w (bsp_rough_data w (ba_ones w) ht nt)).2.2 t e x e ht nt te scan unit

/-- One common multiple covers all spacings needed for the requested
    saving. Use that same count as the endpoint of the scan. -/
theorem bge_sparse (w : rw_marked Q e o f M D P) (hk : rc_count Q e o k) :
    ∃ t x v, rc_count Q e o t ∧ ¬ SameRow Q t o ∧
      BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o t x ∧
      am_mul Q e o k x v ∧ Within Q e o v t := by
  obtain ⟨b,hb,save⟩ := bds_density w hk
  obtain ⟨t,ht,nt,cover⟩ := count_common_multiple w hb
  obtain ⟨x,scan⟩ := bo_exists w (bsp_rough_data w (ba_ones w) ht nt) (rc_null am_refl) ht
  obtain ⟨v,_,kx⟩ := cd_mul w hk (bge_scan w ht nt scan).1
  exact ⟨t,x,v,ht,nt,scan,kx,save t x v ht nt cover scan kx⟩

#print axioms bge_scan
#print axioms bge_scan_one
#print axioms bge_sparse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
