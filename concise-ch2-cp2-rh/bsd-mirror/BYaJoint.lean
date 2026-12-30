import BYaMass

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
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- Fix the terminal layer and any cofinite prime condition first.
    Every contributing term of the one surviving row carries that
    condition, the original grid test, and the signed loss bound
    at its own index for every preceding layer. -/
def BYaJoint (Q : X → X → Prop) (e o A B h i : X) (G : X → X → Prop) : Prop :=
  ∀ U, BVOutside Q e o U →
    ∃ s, rc_count Q e o s ∧ ¬ SameRow Q s o ∧
      BAUnbounded Q e o (BNpOnly Q e o (BSpRough Q e o s G)) ∧
      BWsTogether Q e o (BUCoeff Q e o A B h) i G s ∧
      ∀ d x, BNpOnly Q e o (BSpRough Q e o s G) d x → Smaller Q e o x o →
        ∃ p k, CountPrime Q e o p ∧ ¬ CountDvd Q e o p h ∧ U p ∧
          rpow_at Q e o p k d ∧ ¬ SameRow Q k o ∧ G d x ∧
          BXqGrid Q e o A B h p ∧ BXqLink Q e o (BUCoeff Q e o A B h) i p ∧
          BSpSame Q e o (BUCoeff Q e o A B h) i p ∧ BUlBand Q e o A B h i d

theorem bya_joint (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (axis : SameRow Q A o ∨ SameRow Q B o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    BYaJoint Q e o A B h i G := by
  intro U good
  have data := (bu_reading w hA hB mask).1
  have hi := (bo_layer w data path).1
  obtain ⟨j,ij⟩ := (an_group w).reversible.toProbeSum.total i e
  have hj := rc_succ hi ij
  obtain ⟨r,hr,nr,early⟩ := count_common_multiple w hj
  obtain ⟨s,hs,ns,tests⟩ := bv_join w (bv_keep hr nr)
    (bv_join w good (bxq_link w hA hB mask nh hi))
  have mass := bya_mass w hA hB mask nh axis path hs ns
  refine ⟨s,hs,ns,mass,bws_together w data (bu_start am_refl am_refl) path hs ns ij ?_ mass,?_⟩
  · intro p hp ps
    rcases bsp_compare w hj (.inl hp.1) with jp|⟨u,hu,_,pu⟩
    · exact jp
    exact ((tests p hp ps).1 (early p hp.1 hp.2.1 ⟨u,hu,pu⟩)).elim
  intro d x read neg
  obtain ⟨p,k,hp,ps,pd,nk,dx,same⟩ := bnp_support w data (bu_start am_refl am_refl) path read neg
  obtain ⟨_,up,ph,grid,link⟩ := tests p hp ps
  exact ⟨p,k,hp,ph,up,pd,nk,dx,grid,link,same,bul_band w hA hB mask nh path
    (bmo_count w hp.1 pd) (bmo_live w hp.2.1 pd) dx neg⟩

#print axioms BYaJoint
#print axioms bya_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
