import BExRoot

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

/-- Joint review with the old family held fixed. Every corner passes
    the full extension test there. Taking the outer mark first makes
    every corner fail even freshness over the enlarged family. -/
def BExControl (Q : X → X → Prop) (e o n t A B h i : X) (G : X → X → Prop)
    (C : X → Prop) (x : X) : Prop :=
  BCnSample Q e o (BUCoeff Q e o A B h) G i ∧
  ∃ z V H s l F, BUSpan Q e o A B C x z ∧ BUFree Q e o A B C z ∧
    BInNested Q e o A B n t i C z V H ∧ BVList Q e o A B i V ∧
    BCuList Q e o A B s H ∧ IntrinsicSum Q s e l ∧ rpow_at Q e o n i l ∧
    (∀ a b, V a b → H a b) ∧ (∃ b, V z b) ∧
    (¬ SameRow Q i e → ∃ u v, V u v ∧ ¬ SameRow Q z u) ∧
    (∀ a b, H a b → BPoAt Q e o n t a ∧ BUSpan Q e o A B C z a ∧
      BSgMeet Q e o A B n t C G a b ∧
      ¬ BSgFresh Q e o A B (BUSpan Q e o A B C z) G a b) ∧
    BSgFit Q e o A B V G ∧ BCuList Q e o A B s F ∧ BSgInside Q e o A B n t C z F ∧
    (∀ a b, H a b → BCuFresh Q F a b) ∧
    ∀ I W S r, BORepeat Q e o (BUCoeff Q e o A B h) l I →
      BInStack Q e o (BAOnes Q e) i W → BInStack Q e o (BUCoeff Q e o A B h) i S →
      rc_count Q e o r →
      BVOutside Q e o (fun p => BSgAt Q e o A B V G p ∧ BSgCompare Q e o A B H F I p ∧
        BSzGrid Q e o A B h i l H W S p ∧ BSzGrid Q e o A B h i l F W S p ∧
        BExJoint Q e o A B h i s V H G r p)

theorem bex_control (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ni : ¬ SameRow Q i o) (pow : rpow_at Q e o n s d) (nt : am_mul Q e o n d t)
    (reach : BInReach Q e o A B n t) (chain : BUChain Q e o A B j C)
    (pt : BULive Q e o A B x) (free : BUFree Q e o A B C x) :
    BExControl Q e o n t A B h i G C x := by
  have hi := (bo_layer w (bu_reading w hA hB mask).1 path).1
  have old := (bu_closed w chain).2
  have more : BUAdvance Q e o A B j := ⟨C,x,chain,pt,(bu_interval w old pt).mp free⟩
  obtain ⟨z,mark,xz,fz⟩ := reach.2 C x old pt free
  have hd := bmo_count w prime.1 pow
  obtain ⟨V,H,k,l,steps,dirs,list,kl,nl,sub,inside⟩ :=
    bin_nested w two prime hA hB mask nh (.inl (count_mul w prime.1 hd nt))
      (bhc_signed ⟨d,hd,nt⟩) reach old mark fz hi
  obtain ⟨root,other⟩ := bex_root w steps ni
  obtain ⟨F,marks,one,apart⟩ := bsg_avoid w reach old (bsg_length list) list mark.1 fz
  refine ⟨bcn_sample w hA hB mask nh path (.inr ⟨j,more⟩),z,V,H,k,l,F,xz,fz,steps,dirs,
    list,kl,nl,sub,root,other,?_,(bsg_fit w hA hB mask nh (bex_list dirs) path).mpr am_refl,
    marks,one,apart,fun _ _ _ _ => bex_compare w two prime hA hB mask nh path dirs list kl nl marks apart⟩
  intro a b hit
  obtain ⟨za,pole,fresh⟩ := inside a b hit
  have point := bcu_points w list a b hit
  exact ⟨pole.2,za,(bsg_meet w hA hB mask nh path ni reach chain point).mp fresh,
    fun test => bsg_outside w point test za⟩

#print axioms BExControl
#print axioms bex_control
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
