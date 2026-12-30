import BYuDirect
import BYuInterval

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

/-- The prime that passed the original test must also pass U. A single
    exponent b bounds the original first sign. Through E one more step
    suffices for every layer. The underlying prime never changes. -/
def BYuHit (Q : X → X → Prop) (e o A B h E t N : X) (U' : X → Prop) (p : X) : Prop :=
  BYuPower Q e o A B h t N p ∧ U' p ∧ BXqGrid Q e o A B h p ∧
    BLjPair Q e o (BUCoeff Q e o A B h) E p ∧ BYqBoth Q e o (BUCoeff Q e o A B h) ∧
    ∃ b c q, rpow_at Q e o p b q ∧ Within Q e o q N ∧ IntrinsicSum Q b e c ∧
      BXqFirst Q e o (BUCoeff Q e o A B h) p b ∧
      ∀ j H, BORepeat Q e o (BUCoeff Q e o A B h) j H → Within Q e o j E →
        BXqFirst Q e o H p c ∧ BYuOften Q e o H

theorem byu_hit (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) {U' : X → Prop}
    (all : ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p t →
      U' p ∧ ¬ CountDvd Q e o p h ∧ BXqGrid Q e o A B h p ∧
        BXqLink Q e o (BUCoeff Q e o A B h) E p)
    (hit : BYuPower Q e o A B h t N p) : BYuHit Q e o A B h E t N U' p := by
  obtain ⟨hp,_,pt,b,q,z,pow,nb,qN,qz,neg⟩ := hit
  obtain ⟨ok,_,grid,link⟩ := all p hp pt
  have red : BSpRed Q e o (BUCoeff Q e o A B h) p := ⟨b,q,z,pow,nb,qz,neg⟩
  have both := (byq_core w A B h hA hB mask nh).2.2.1.mp
    ⟨q,z,bmo_count w hp.1 pow,bmo_live w hp.2.1 pow,qz,neg⟩
  have data := (bu_reading w hA hB mask).1
  have first : BXqFirst Q e o (BUCoeff Q e o A B h) p b :=
    (blj_first w data (bu_start am_refl am_refl) hp (rpow_count pow)).resolve_left
      (fun clear => blj_conflict w (clear b q z pow (bo_inside w) qz) neg)
  obtain ⟨c,bc⟩ := (an_group w).reversible.toProbeSum.total b e
  refine ⟨⟨hp,(all p hp pt).2.1,pt,b,q,z,pow,nb,qN,qz,neg⟩,ok,grid,link.1.mp red,both,
    b,c,q,pow,qN,bc,first,?_⟩
  intro j H path jE
  have next := (link.2 j H path jE).2 b c (rpow_count pow) bc first
  refine ⟨next,?_⟩
  obtain ⟨k,i,d,x,hk,ki,_,pd,dx,low,_⟩ := next
  obtain ⟨_,m,col,_,pm⟩ := (rpow_cases pd).resolve_left (fun bad => roc_live w hk ki bad.1)
  exact byu_interval w hA hB mask nh path hp pd ⟨m,bmo_count w hp.1 col,pm⟩ dx low

/-- First fix the common restrictions, then the constants. Any single
    bounded interval at any depth supplies the whole conclusion. -/
def BYuRun (Q : X → X → Prop) (e o A B h E : X) (U' : X → Prop) : Prop :=
  ∃ t α β, rc_count Q e o t ∧ ¬ SameRow Q t o ∧
    rc_count Q e o α ∧ ¬ SameRow Q α o ∧ rc_count Q e o β ∧ ¬ SameRow Q β o ∧
    BYuChoice Q e o A B h t α β ∧
    ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
    ∀ k x u l a m N, rc_count Q e o k → rc_count Q e o x → ¬ SameRow Q x o →
      am_mul Q e o β k u → IntrinsicSum Q u e l → am_mul Q e o l l a →
      Within Q e o a x → am_mul Q e o α x m → am_mul Q e o m m N →
      BYuWindow Q e o G x m k → ∃ p, BYuHit Q e o A B h E t N U' p

def BYuJoint (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
    ∀ E, rc_count Q e o E → ∀ U', BVOutside Q e o U' → BYuRun Q e o A B h E U'

theorem byu_joint (w : rw_marked Q e o f M D P) (core : BYuCore Q e o) :
    BYuJoint Q e o := by
  intro A B h hA hB mask nh E hE U' outside
  obtain ⟨t,ht,nt,all⟩ := bv_join w outside (bxq_link w hA hB mask nh hE)
  obtain ⟨α,β,hα,nα,hβ,nβ,choice⟩ := core A B h hA hB mask nh t ht nt
  refine ⟨t,α,β,ht,nt,hα,nα,hβ,nβ,choice,?_⟩
  intro i G path k x u l a m N hk hx nx βk ue ll ax αx mm small
  rcases choice i G path k x u l a m N hk hx nx βk ue ll ax αx mm with large|⟨p,power⟩
  · obtain ⟨n,z,r,v,hn,nn,xn,nm,read,sq,kr,bad⟩ := large
    exact False.elim (bad (be_read w (small n z hn nn xn nm read) am_one_left sq kr))
  exact ⟨p,byu_hit w hA hB mask nh all power⟩

#print axioms BYuHit
#print axioms byu_hit
#print axioms BYuRun
#print axioms BYuJoint
#print axioms byu_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
