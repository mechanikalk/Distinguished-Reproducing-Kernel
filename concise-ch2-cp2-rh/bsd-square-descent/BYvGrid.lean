import BYvDirect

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

/-- A complete block on every spacing d containing p, starting
    at a multiple of d. The first n is between d² and d²(d²+1).
    This includes the whole p by p grid and all further products. -/
def BYvGrid (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (m p : X) : Prop :=
  ∀ d, rc_count Q e o d → ¬ SameRow Q d o → CountDvd Q e o p d →
    ∃ c s N n a, am_mul Q e o d d c ∧ IntrinsicSum Q c e s ∧ am_mul Q e o c s N ∧
      rc_count Q e o n ∧ Smaller Q e o c n ∧ Within Q e o n N ∧
      rc_count Q e o a ∧ CountDvd Q e o d a ∧ Smaller Q e o n a ∧
      (∃ b, rc_count Q e o b ∧ Within Q e o b d ∧ IntrinsicSum Q n b a) ∧
      ∀ i t, rc_count Q e o i → Within Q e o i d → IntrinsicSum Q a i t →
        BYvThree Q e o G m t

theorem byv_grid (w : rw_marked Q e o f M D P) (run : BYvReturnRun Q e o G)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) :
    BVOutside Q e o (BYvGrid Q e o G m) := by
  obtain ⟨b,hb,late⟩ := run m hm nm
  obtain ⟨u,hu,nu,early⟩ := count_common_multiple w hb
  refine ⟨u,hu,nu,?_⟩
  intro p hp pu d hd nd pd
  obtain ⟨v,hv,_,bv⟩ := (bds_bound w (.inl hp.1) hb).resolve_right
    (fun pb => pu (early p hp.1 hp.2.1 pb))
  obtain ⟨c,hc,dd⟩ := cd_mul w hd hd
  have bc := within_trans w ⟨v,hv,bv⟩
    (within_trans w (divisor_within w hp.1 nd pd) (count_square_bound w hd dd))
  obtain ⟨s,cs⟩ := (an_group w).reversible.toProbeSum.total c e
  obtain ⟨N,_,csN⟩ := cd_mul w hc (rc_succ hc cs)
  obtain ⟨n,r,_,hn,cn,nN,root,_,_,blocks⟩ := late c s N hc (aq_live w dd nd nd) bc cs csN
  obtain ⟨j,hj,nj,cj⟩ := cn
  obtain ⟨a,ha,da,na,shift,all⟩ := blocks d hd nd (root.2.2 d c hd dd ⟨j,hj,cj⟩)
  exact ⟨c,s,N,n,a,dd,cs,csN,hn,⟨j,hj,nj,cj⟩,nN,ha,da,na,shift,all⟩

#print axioms BYvGrid
#print axioms byv_grid
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
