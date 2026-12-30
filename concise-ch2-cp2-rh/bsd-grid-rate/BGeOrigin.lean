import BGeTerms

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

/-- A mark can give the exact rate at every sufficiently wide retained
    prime and still be forbidden by the original span condition. -/
theorem bge_origin (w : rw_marked Q e o f M D P) :
  ∀ A, Whole Q e o A → ¬ SameRow Q A o →
    ∃ h r, BUMask Q e o A o h ∧ ¬ SameRow Q h o ∧
      rc_count Q e o r ∧ Box Q e o A r ∧ Box Q e o o r ∧
      (∀ x y, BVOne Q o x y → BCeIn Q e o r x y) ∧
      (∀ C, ¬ BCeTrial Q e o A o e C (BVOne Q o)) ∧
      (∃ p, CountPrime Q e o p ∧ ¬ CountDvd Q e o p h ∧ BCeWide Q e o r p) ∧
      ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p h → BCeWide Q e o r p →
        (∃ v u c, BGeTerms Q e o A o p o e (BVOne Q o) v u c) ∧
        ∀ v u c, BGeTerms Q e o A o p o e (BVOne Q o) v u c →
          BGeRead Q e o (BFsInside Q e o p) (BUCoeff Q e o A o h) v u := by
  intro A hA na
  obtain ⟨list,no,⟨h,_,mask,nh,_⟩,_⟩ := bv_example w hA na
  have zero : Whole Q e o o := .inl (rc_null am_refl)
  have oe := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  obtain ⟨r,hr,ar,br,inside⟩ := bce_cover w hA zero (bex_list list)
  have eligible := bce_prime w ((bu_mask w hA zero).2 h mask).1 nh hr
  refine ⟨h,r,mask,nh,hr,ar,br,inside,?_,eligible,?_⟩
  · exact fun C trial => no e C (bce_restore trial (fun _ _ => bpo_member w list))
  intro p hp ph wide
  have candidates := bce_candidates (bex_list list) inside
  refine ⟨bge_terms w hr ar br hp wide candidates (rc_null am_refl) oe,?_⟩
  rintro v u c ⟨a,s,x,d,l,y,read,ae,xe,hl,le,pv,ly,dy,_⟩
  exact (bge_points w hr ar br mask hp ph wide candidates read ae xe
    (bo_begin am_refl) oe hl le pv ly dy).mp (fun _ _ => bpo_member w list)

#print axioms bge_origin
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
