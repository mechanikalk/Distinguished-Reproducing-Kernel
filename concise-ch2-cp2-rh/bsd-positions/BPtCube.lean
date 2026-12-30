import BPtCorners
import BPtFresh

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

/-- The signed multiplicity and every corner comparison can be read
    on a common grid. The cube, earlier list, layers, and the row
    giving the signed difference are fixed before v, b and p. -/
theorem bpt_cube (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e j) (prime : CountPrime Q e o j)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) l H)
    (hi : rc_count Q e o i) (il : IntrinsicSum Q i e l)
    (chain : BUChain Q e o A B l C) :
    ∃ k F V s t r G, BInPoles Q e o A B j k l C F V ∧ BVList Q e o A B l F ∧
      BCuList Q e o A B s V ∧ IntrinsicSum Q s e t ∧ rpow_at Q e o j l t ∧
      (∀ x y, F x y → V x y) ∧
      (∀ x y, V x y → C x ∧ (BPtSeen Q e o A B h j F H x y ↔ BVFresh Q F x)) ∧
      rpow_at Q e o j i r ∧ IntrinsicSum Q r r t ∧
      BInStack Q e o (BUCoeff Q e o A B h) i G ∧
      BInRead Q e o j i l (BUCoeff Q e o A B h) G ∧
      ∀ v b, ZRational Q e o v → BPoClear Q e o j v → rc_count Q e o b →
        BVOutside Q e o (fun p => BInGrid Q e o A B h l r t V G p ∧
          BPtMarks Q e o A B h V v b p) := by
  have pow : rpow_at Q e o j o e :=
    (rpow_zero_iff w (cd_axis w prime.1) am_refl).mpr am_refl
  obtain ⟨k,_,hk,ek,reach⟩ := bin_reach w two prime hA hB mask nh pow
  obtain ⟨F,V,s,t,steps,list,cube,st,jl,sub,inside,_,_,_,compare⟩ :=
    bin_joint w two prime hA hB mask nh hk ek reach chain
  obtain ⟨r,G,jr,rr,stack,read,grid⟩ := compare i hi il
  have poles := fun x y hit => (reach.1 x (inside x y hit).2).2
  refine ⟨k,F,V,s,t,r,G,steps,list,cube,st,jl,sub,?_,jr,rr,stack,read,?_⟩
  · intro x y hit
    have eq := bpt_same (x:=x) (y:=y) w two prime hA hB mask nh path list
    exact ⟨(inside x y hit).1,eq.trans ⟨fun result => result.2.2,
      fun fresh => ⟨bcu_points w cube x y hit,poles x y hit,fresh⟩⟩⟩
  exact fun _ _ rv clear hb => bv_join w grid
    (bpt_corners w two prime hA hB mask nh cube poles rv clear hb)

#print axioms bpt_cube
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
