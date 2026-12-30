import BYvHit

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

/-- At every sufficiently late c a whole run starts before or at
    c(c+1). Its length is any fixed multiple of the root at its start. -/
theorem byv_runs (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (small : BCrSmall Q e o G) (thin : BOThin Q e o (BODiv Q e o G))
    (flat : BWnFlat Q e o G) (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (hC : rc_count Q e o A) (nC : ¬ SameRow Q A o) :
    ∃ b, rc_count Q e o b ∧ ∀ c s N, rc_count Q e o c → ¬ SameRow Q c o →
      Within Q e o b c → IntrinsicSum Q c e s → am_mul Q e o c s N →
      ∃ n r l, rc_count Q e o n ∧ Smaller Q e o c n ∧ Within Q e o n N ∧
        BWnRoot Q e o n r ∧ am_mul Q e o A r l ∧ ∀ j t x y z, rc_count Q e o j →
          Within Q e o j l → IntrinsicSum Q n j t → BOTotal Q e o G t x →
          am_mul Q e o m x y → am_mul Q e o t t z → Box Q e o y z := by
  obtain ⟨p,two⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨k,hk,pm⟩ := cd_mul w (rc_succ (count_one w) two) hm
  have nk := aq_live w pm (ri_two_live w two) nm
  obtain ⟨b,hb,late⟩ := flat k A hk nk hC nC
  obtain ⟨a,ha,hit⟩ := byv_hit w data small thin hk nk
  obtain ⟨d,hd,both⟩ := bb_middle_after w hb ha
  refine ⟨d,hd,?_⟩
  intro c g N hc nc dc cg cgN
  obtain ⟨bc,ac,_⟩ := both c dc
  obtain ⟨n,u,v,s,hn,an',nN,left,ku,sq,first⟩ := hit c g N hc nc ac cg cgN
  obtain ⟨r,root⟩ := bwn_root w hn
  obtain ⟨l,_,Cr⟩ := cd_mul w hC root.1
  refine ⟨n,r,l,hn,an',nN,root,Cr,?_⟩
  obtain ⟨q,hq,nq,aq⟩ := an'
  have nn := (ro_rise w (roc_nonnegative w hc) ⟨roc_nonnegative w hq,nq⟩ aq).2
  have bn := within_trans w bc ⟨q,hq,aq⟩
  intro j t x y z hj jl nj right mx tt
  obtain ⟨d,ud⟩ := (an_group w).reversible.onto u x
  obtain ⟨A,kd,_⟩ := am_total w (cd_axis w hk) d
  obtain ⟨B,kx,_⟩ := am_total w (cd_axis w hk) x
  have last := late n r l j t u x d A s hn nn bn root Cr hj jl nj left right ud kd sq
  exact be_extent w (be_both w hn (count_add w hn hj nj) ⟨j,hj,nj⟩ sq tt)
    (bb_middle_half w two hm pm (bo_signed w (bo_sum_data w data) right)
      (count_mul w hn hn sq) mx kx (fun _ ss => be_plus w first last (ag_distrib w ud ku kd kx) ss))

#print axioms byv_runs
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
