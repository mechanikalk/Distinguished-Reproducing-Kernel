import BYwBudget2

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
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- At the j-th square block, J times the prefix sum s leaves a
    nonnegative difference δ below A + jc, with jδ at least JA. -/
def BYwBudgetSlack (Q : X → X → Prop) (e o J A c j s : X) : Prop :=
  ∃ x y z δ ε ζ, am_mul Q e o J s x ∧ am_mul Q e o j c y ∧
    IntrinsicSum Q A y z ∧ rc_count Q e o δ ∧ IntrinsicSum Q x δ z ∧
    am_mul Q e o J A ε ∧ am_mul Q e o j δ ζ ∧ Within Q e o ε ζ

/-- Let k = j+1. From ε ≤ jδ and k²σ ≤ ε + k²c obtain
    k²σ + k(jδ) ≤ k²(δ+c). First remove σ, then cancel k. -/
theorem byw_budget_balance (w : rw_marked Q e o f M D P)
    (hj : rc_count Q e o j) (jk : IntrinsicSum Q j e k) (kk : am_mul Q e o k k l)
    (hd : rc_count Q e o δ) (jd : am_mul Q e o j δ ζ) (low : Within Q e o ε ζ)
    (hc : rc_count Q e o c) (hs : rc_count Q e o σ)
    (ls : am_mul Q e o l σ β) (lc : am_mul Q e o l c α)
    (ea : IntrinsicSum Q ε α E) (cost : Within Q e o β E) :
    ∃ d m n, rc_count Q e o d ∧ IntrinsicSum Q δ c m ∧ IntrinsicSum Q σ d m ∧
      am_mul Q e o k d n ∧ Within Q e o ε n := by
  have hk := rc_succ hj jk
  have nk := roc_live w hj jk
  have hl := count_mul w hk hk kk
  have plus := (an_group w).reversible.toProbeSum.total
  have hz := count_mul w hj hd jd
  obtain ⟨φ,_,kd⟩ := cd_mul w hk hd
  obtain ⟨η,_,ld⟩ := cd_mul w hl hd
  obtain ⟨u,hu,kz⟩ := cd_mul w hk hz
  have uf := ad_right w (an_group w) jk (packet_commute w kd jd kz) am_one_left
    (bhc_assoc w kk kd ld)
  have ef := within_trans w low
    (show Within Q e o ζ φ from ⟨δ,hd,ad_right w (an_group w) jk jd am_one_left kd⟩)
  obtain ⟨i,eu⟩ := plus ε u
  obtain ⟨a,ia⟩ := plus i α
  have ue := az_rotate w (an_swap w eu) ea ia
  obtain ⟨x,ub⟩ := plus u β
  obtain ⟨m,dc⟩ := plus δ c
  have hm := count_add w hd hc dc
  obtain ⟨t,_,lm⟩ := cd_mul w hl hm
  have et := ag_distrib w dc ld lc lm
  have xt := within_trans w (bds_harmonic_add w (bo_inside w) cost ub ue)
    (bds_harmonic_add w (bds_harmonic_add w ef (bo_inside w) eu (an_swap w uf))
      (bo_inside w) ia et)
  obtain ⟨d,hD,sd⟩ := be_order w hl (aq_live w kk nk nk) hs hm ls lm
    (within_trans w ⟨u,hu,an_swap w ub⟩ xt)
  obtain ⟨n,hn,kn⟩ := cd_mul w hk hD
  obtain ⟨y,_,ly⟩ := cd_mul w hl hD
  have uy := be_skip w ub (an_swap w (ag_distrib w sd ls ly lm)) xt
  exact ⟨d,m,n,hD,dc,sd,kn,within_trans w low
    (be_order w hk nk hz hn kz (bhc_assoc w kk kn ly) uy)⟩

theorem byw_budget_step (w : rw_marked Q e o f M D P)
    (hJ : rc_count Q e o J) (hB : rc_count Q e o B) (JB : am_mul Q e o J B c)
    (hj : rc_count Q e o j) (jk : IntrinsicSum Q j e k) (kk : am_mul Q e o k k l)
    (old : BYwBudgetSlack Q e o J A c j x) (hv : rc_count Q e o v) (xv : IntrinsicSum Q x v s)
    (lv : am_mul Q e o l v u) (lB : am_mul Q e o l B y)
    (Ay : IntrinsicSum Q A y z) (uz : Within Q e o u z) :
    BYwBudgetSlack Q e o J A c k s := by
  obtain ⟨x',y',z',δ,ε,ζ,Jx,jc,Ay',hd,xd,JA,jd,low⟩ := old
  have plus := (an_group w).reversible.toProbeSum.total
  have hc := count_mul w hJ hB JB
  obtain ⟨σ,hs,Jv⟩ := cd_mul w hJ hv
  obtain ⟨β,Ju,_⟩ := am_total w (cd_axis w hJ) u
  obtain ⟨α,Jy,_⟩ := am_total w (cd_axis w hJ) y
  obtain ⟨E',Jz,_⟩ := am_total w (cd_axis w hJ) z
  obtain ⟨d,m,n,hD,dc,sd,kn,en⟩ := byw_budget_balance w hj jk kk hd jd low hc hs
    (packet_commute w Jv lv Ju) (packet_commute w JB lB Jy)
    (ag_distrib w Ay JA Jy Jz) (be_mono w hJ uz Ju Jz)
  obtain ⟨X',Js,_⟩ := am_total w (cd_axis w hJ) s
  obtain ⟨Y',_,kc⟩ := cd_mul w (rc_succ hj jk) hc
  obtain ⟨Z',zc⟩ := plus z' c
  have YC := ad_right w (an_group w) jk jc am_one_left kc
  have Xs := ag_distrib w xv Jx Jv Js
  exact ⟨X',Y',Z',d,ε,n,Js,kc,az_rotate w Ay' YC zc,hD,
    defect_assoc w Xs sd (az_rotate w xd dc zc),JA,kn,en⟩

#print axioms BYwBudgetSlack
#print axioms byw_budget_balance
#print axioms byw_budget_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
