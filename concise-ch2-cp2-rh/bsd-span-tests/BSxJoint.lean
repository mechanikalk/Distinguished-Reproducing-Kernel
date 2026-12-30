import BSxRank
import BSxGrowth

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

/-- A single history, chosen before every precision, endpoint, and
    prime cutoff. Test a point in each new part of its span on the
    very same successor row. This gives the conjunction exactly. -/
theorem bsx_joint (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e j) (prime : CountPrime Q e o j)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (il : IntrinsicSum Q i e l)
    (next : BORepeat Q e o (BUCoeff Q e o A B h) l H) :
    (BUIndependent Q e o A B l ∧ BOFades Q e o (BUCoeff Q e o A B h) l) ↔
      ∃ C F u y, BVPick Q e o A B i C F ∧ BSxSmall Q e o A B h j C F G H u y ∧
        ∀ t, BUSpan Q e o A B C u t → ¬ C t →
          ∃ v b, BUSpan Q e o A B C t v ∧ BSxSmall Q e o A B h j C F G H v b := by
  have rank := bsx_rank w two prime hA hB mask nh path il next
  constructor
  · rintro ⟨ind,fade⟩
    obtain ⟨C,F,u,y,pick,step⟩ := rank.mp ind
    obtain ⟨chain,list,_⟩ := bv_forget w pick
    have old := (bu_closed w chain).2
    obtain ⟨seen,free⟩ := (bsx_step w two prime hA hB mask nh path il next list old).mp step
    refine ⟨C,F,u,y,pick,(bsx_growth w two prime hA hB mask nh path il next list old
      seen free).mp fade,?_⟩
    intro t ut ct
    obtain ⟨v,b,x,a,tv,pair⟩ := step.2 t ut ct
    have vis := pair.2.2.1.1
    have miss : ¬ C v := by
      obtain ⟨_,_,xv,_⟩ := (bsx_pair w two prime hA hB mask nh path il next list old vis).mp pair
      exact fun cv => xv (bu_old cv)
    exact ⟨v,b,tv,(bsx_growth w two prime hA hB mask nh path il next list old vis
      (bu_replace free (bu_nested ut tv) miss)).mp fade⟩
  rintro ⟨C,F,u,y,pick,small,all⟩
  obtain ⟨keep,fade⟩ := bsx_force w prime hA hB mask nh next small
  refine ⟨rank.mpr ⟨C,F,u,y,pick,keep,?_⟩,fade⟩
  intro t ut ct
  obtain ⟨v,b,tv,test⟩ := all t ut ct
  obtain ⟨g,hg,each⟩ := test j prime.1 prime.2.1
  obtain ⟨x,a,_,pair,_⟩ := each g g hg hg
  exact ⟨v,b,x,a,tv,pair⟩

#print axioms bsx_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
