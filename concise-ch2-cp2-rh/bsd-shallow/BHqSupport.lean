import BHqTest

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

/-- When this layer fades, it suffices to test a fixed pair on
    contributing columns after each finite omission. The forward
    implication uses fading only to supply the columns. -/
theorem bhq_support (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (thin : BOThin Q e o G) (marks : BCuList Q e o A B s F)
    (sd : IntrinsicSum Q s d i)
    (hx : ZRational Q e o x) (hy : ZRational Q e o y) :
    (BUPoint Q e o A B x y ∧ BCuFresh Q F x y) ↔
    ∀ t, rc_count Q e o t → ¬ SameRow Q t o →
      ∃ p, CountPrime Q e o p ∧ ¬ CountDvd Q e o p t ∧ ¬ CountDvd Q e o p h ∧
        BSpSame Q e o (BUCoeff Q e o A B h) i p ∧
        BHqAt Q e o A B d (BVInsert Q F x y) (BOTotal Q e o G) p := by
  have test := bhq_test w hA hB mask nh marks hx hy
  constructor
  · intro yes t ht nt
    obtain ⟨b,hb,nb,checks,mass,_⟩ := bws_restrict w hA hB mask nh path thin test ht nt
    have data := (bu_reading w hA hB mask).1
    have src := (bo_layer w data path).2
    obtain ⟨_,_,_,_,read,neg⟩ := bnp_live w (bnp_only w (bsp_rough_data w src hb nb)) mass
    obtain ⟨p,_,hp,miss,_,_,_,same⟩ :=
      bnp_support w data (bu_start am_refl am_refl) path read neg
    obtain ⟨pt,ph,check⟩ := checks p hp miss
    exact ⟨p,hp,pt,ph,same,(check i G d path sd).mpr yes⟩
  intro all
  obtain ⟨b,hb,nb,check⟩ := test
  obtain ⟨p,hp,miss,_,_,hit⟩ := all b hb nb
  exact (check p hp miss i G d path sd).mp hit

#print axioms bhq_support
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
