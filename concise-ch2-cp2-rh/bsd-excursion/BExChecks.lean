import BExControl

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

/-- Keep the marked counts, the sizes, the pole threshold, the joint
    tests on every common grid, and the growth equivalences for active
    slices. No choice of free extension appears in this predicate. -/
def BExChecks (Q : X → X → Prop) (e o n t A B h : X) : Prop :=
  ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G → ¬ SameRow Q i o →
    BCnSample Q e o (BUCoeff Q e o A B h) G i ∧
    ∃ V H s l F, BVList Q e o A B i V ∧ BSgFit Q e o A B V G ∧
      BCuList Q e o A B s H ∧ IntrinsicSum Q s e l ∧ rpow_at Q e o n i l ∧
      (∀ a b, V a b → H a b) ∧ (∀ a b, H a b → BPoAt Q e o n t a) ∧
      BCuList Q e o A B s F ∧ (∀ a b, H a b → BCuFresh Q F a b) ∧
      (∀ a b, F a b → BPoAt Q e o n t a) ∧
      ∀ I W S r, BORepeat Q e o (BUCoeff Q e o A B h) l I →
        BInStack Q e o (BAOnes Q e) i W → BInStack Q e o (BUCoeff Q e o A B h) i S →
        rc_count Q e o r →
        BVOutside Q e o (fun p => BSgAt Q e o A B V G p ∧ BSgCompare Q e o A B H F I p ∧
          BSzGrid Q e o A B h i l H W S p ∧ BSzGrid Q e o A B h i l F W S p ∧
          BExJoint Q e o A B h i s V H G r p)

/-- Even at every positive depth together these tests are equivalent
    to existence of the first independent direction. The reverse proof
    only needs the list at length 2h+1 on the same masked equation. -/
theorem bex_checks (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (pow : rpow_at Q e o n s d) (nt : am_mul Q e o n d t)
    (reach : BInReach Q e o A B n t) :
    BUIndependent Q e o A B e ↔ BExChecks Q e o n t A B h := by
  have grp := an_group w
  constructor
  · intro first i G path ni
    have step := (grp.reversible.toProbeSum.zero (ra_origin w) e).1
    obtain ⟨C,x,chain,pt,interval⟩ := (bu_advance w (rc_null am_refl) step).mp first
    have free := (bu_interval w (bu_closed w chain).2 pt).mpr interval
    obtain ⟨sample,z,V,H,k,l,F,_,_,_,dirs,list,kl,nl,sub,_,_,inside,fit,marks,
        ⟨_,_,_,_,other⟩,apart,all⟩ :=
      bex_control w two prime hA hB mask nh path ni pow nt reach chain pt free
    exact ⟨sample,V,H,k,l,F,dirs,fit,list,kl,nl,sub,fun a b hit => (inside a b hit).1,
      marks,apart,fun a b hit => (other a b hit).2.1,all⟩
  intro checks
  obtain ⟨r,hr,hn⟩ := cd_mul w ((bu_mask w hA hB).2 h mask).1 prime.1
  obtain ⟨i,ri⟩ := grp.reversible.toProbeSum.total r e
  obtain ⟨G,path⟩ := bo_supply (F := BUCoeff Q e o A B h) (rc_succ hr ri)
  obtain ⟨_,V,_,_,_,_,dirs,_⟩ := checks i G path (roc_live w hr ri)
  exact (bpo_first w two prime hA hB mask nh hn ri).2.mpr ⟨V,dirs⟩

#print axioms BExChecks
#print axioms bex_checks
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
