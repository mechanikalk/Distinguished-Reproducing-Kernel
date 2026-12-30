import BPtStep
import BPtCube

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

/-- Keep every simultaneous positional comparison and both signed
    readings. If the lists need not arise from successive strict
    enlargements, this is equivalent to just the first step, for
    ANY requested positive depth l. -/
theorem bpt_single (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e j) (prime : CountPrime Q e o j)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) l H)
    (hi : rc_count Q e o i) (il : IntrinsicSum Q i e l) :
    BUIndependent Q e o A B e ↔
    ∃ F V s t r G, BVList Q e o A B l F ∧
      BCuList Q e o A B s V ∧ IntrinsicSum Q s e t ∧ rpow_at Q e o j l t ∧
      (∀ x y, F x y → V x y) ∧
      (∀ x y, V x y →
        BPtSeen Q e o A B h j (fun _ _ => False) (BUCoeff Q e o A B h) x y ∧
        (BPtSeen Q e o A B h j F H x y ↔ BVFresh Q F x)) ∧
      rpow_at Q e o j i r ∧ IntrinsicSum Q r r t ∧
      BInStack Q e o (BUCoeff Q e o A B h) i G ∧
      BInRead Q e o j i l (BUCoeff Q e o A B h) G ∧
      ∀ v b, ZRational Q e o v → BPoClear Q e o j v → rc_count Q e o b →
        BVOutside Q e o (fun p => BInGrid Q e o A B h l r t V G p ∧
          BPtMarks Q e o A B h V v b p) := by
  have nl := roc_live w hi il
  constructor
  · intro first
    have pow : rpow_at Q e o j o e :=
      (rpow_zero_iff w (cd_axis w prime.1) am_refl).mpr am_refl
    obtain ⟨k,jk,_,_,reach⟩ := bin_reach w two prime hA hB mask nh pow
    have checks := (bex_checks w two prime hA hB mask nh pow jk reach).mp first
    obtain ⟨_,F,V,s,t,_,list,_,cube,st,jl,sub,inside,_⟩ := checks l H path nl
    have pole : ∀ x y, V x y → BPoFamily Q e o A B j j x :=
      fun x y hit => reach.1 x ⟨⟨y,bcu_points w cube x y hit⟩,inside x y hit⟩
    obtain ⟨_,_,_,compare⟩ := bin_comparison w two prime hA hB mask nh cube st jl pole
    obtain ⟨r,G,jr,rr,stack,read,grid⟩ := compare i hi il
    refine ⟨F,V,s,t,r,G,list,cube,st,jl,sub,?_,jr,rr,stack,read,?_⟩
    · intro x y hit
      have eq := bpt_same (x:=x) (y:=y) w two prime hA hB mask nh path list
      have pt := bcu_points w cube x y hit
      have px := (pole x y hit).2
      exact ⟨bpt_fixed w two prime hA hB mask nh
          (bo_begin (show SameRow Q o o from am_refl)) (bv_empty am_refl) pt
          (fun _ _ bad => False.elim bad) px,
        eq.trans ⟨fun result => result.2.2,fun fresh => ⟨pt,px,fresh⟩⟩⟩
    exact fun _ _ rv clear hb => bv_join w grid
      (bpt_corners w two prime hA hB mask nh cube (fun x y hit => (pole x y hit).2) rv clear hb)
  rintro ⟨F,V,_,_,_,_,list,_,_,_,sub,visible,_⟩
  have populated : ∃ x y, F x y := by
    refine list (fun m I => ¬ SameRow Q m o → ∃ x y, I x y) ?_ ?_ nl
    · exact fun _ mo live => False.elim (live mo)
    exact fun _ _ _ x y _ _ _ _ _ => ⟨x,y,.inr ⟨am_refl,am_refl⟩⟩
  obtain ⟨x,y,hit⟩ := populated
  exact (bpt_first w two prime hA hB mask nh).mpr ⟨x,y,(visible x y (sub x y hit)).1⟩

#print axioms bpt_single
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
