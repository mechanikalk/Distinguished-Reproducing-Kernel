import BYvAlign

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

theorem byv_common (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (small : BCrSmall Q e o G) (thin : BOThin Q e o (BODiv Q e o G))
    (flat : BWnFlat Q e o G) : BYvReturnRun Q e o G := by
  intro m hm nm
  obtain ⟨p,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have hp := rc_succ (count_one w) two
  have np := ri_two_live w two
  obtain ⟨k,hk,pm⟩ := cd_mul w hp hm
  have nk := aq_live w pm np nm
  obtain ⟨a,ha,runs⟩ := byv_runs w data small thin flat hk nk hp np
  obtain ⟨d,hd,upper⟩ := thin k hk nk
  obtain ⟨b,hb,both⟩ := bb_middle_after w ha hd
  refine ⟨b,hb,?_⟩
  intro c s N hc nc bc cs csN
  obtain ⟨ac,dc,_⟩ := both c bc
  obtain ⟨n,r,l,hn,cn,nN,root,pr,success⟩ := runs c s N hc nc ac cs csN
  have rr := (ri_double w two).mp pr
  have run : ∀ j t, rc_count Q e o j → Within Q e o j l →
      IntrinsicSum Q n j t → BYvThree Q e o G m t := by
    intro j t hj jl nj
    obtain ⟨v,hv,nv,cv⟩ := bh_up w cn ⟨j,hj,nj⟩
    have nt := (ro_rise w (roc_nonnegative w hc) ⟨roc_nonnegative w hv,nv⟩ cv).2
    have ht := count_add w hn hj nj
    have dt := within_trans w dc ⟨v,hv,cv⟩
    exact byv_three w data two hm pm ht (fun x y z => success j t x y z hj jl nj)
      (fun z y u => upper t z y u ht nt dt)
  exact ⟨n,r,l,hn,cn,nN,root,rr,run,fun _ hD nD dr => byv_align w hn hD nD dr rr run⟩

/-- No auxiliary growth assumption on the earlier layer. The
    first-sum estimate and local control are supplied on that very layer. -/
def BYvCore (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
    ∀ i j G, BORepeat Q e o (BUCoeff Q e o A B h) i G → IntrinsicSum Q i e j →
      BOFades Q e o (BUCoeff Q e o A B h) j → BYvReturnRun Q e o G

theorem byv_core (w : rw_marked Q e o f M D P) : BYvCore Q e o := by
  intro A B h hA hB mask nh i j G path ij fade
  have src := (bu_reading w hA hB mask).1
  have thin := (bo_replace w src src
    (fun x _ _ hx nx => src.2.2 x x _ _ hx nx am_refl) (bo_more path ij) am_refl).mp fade
  exact byv_common w (bo_layer w src path).2 (bcv_first w hA hB mask nh path) thin
    (bdv_local w hA hB mask nh path fade)

#print axioms byv_common
#print axioms BYvCore
#print axioms byv_core
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
