import BSxRoom
import BSxPair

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

/-- Fix u and its ordinate before the interval and the prime
    cutoff. After marking u, the very same x supplies the whole
    interval and also excludes recovery of u from C[x]. -/
theorem bsx_sample (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e j) (prime : CountPrime Q e o j)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (il : IntrinsicSum Q i e l)
    (next : BORepeat Q e o (BUCoeff Q e o A B h) l H)
    (list : BVList Q e o A B i F) (old : BUClosed Q e o A B C)
    (seen : BPtSeen Q e o A B h j F G u y) (free : BUFree Q e o A B C u) :
    ∃ b, rc_count Q e o b ∧ ∀ m t, rc_count Q e o m → rc_count Q e o t →
      ∃ x a z, BSxPair Q e o A B h j C F G H u y x a ∧ IntrinsicSum Q a z o ∧
        ∀ c, rc_count Q e o c → ¬ SameRow Q c o → Within Q e o b c → Within Q e o c m →
          ∃ p v n d r, ¬ Within Q e o p t ∧
            BPtMark Q e o A B h (BVInsert Q F u y) H x a z c p v n d d ∧
            am_mul Q e o j d r ∧ Within Q e o p r := by
  obtain ⟨pt,_,new⟩ := (bpt_same w two prime hA hB mask nh path list).mp seen
  obtain ⟨b,hb,room⟩ := bsx_room w two prime hA hB mask nh next
    (bv_insert list il pt new) old ⟨y,pt⟩ free
  refine ⟨b,hb,?_⟩
  intro m t hm ht
  obtain ⟨x,a,z,ux,cx,xu,az,after,each⟩ := room m t hm ht
  exact ⟨x,a,z,(bsx_pair w two prime hA hB mask nh path il next list old seen).mpr
    ⟨ux,cx,xu,after⟩,az,each⟩

/-- A visible generator alone does not settle freedom. In every
    proposed new part of its span, require the two fixed tests. -/
def BSxStep (Q : X → X → Prop) (e o A B h j : X) (C : X → Prop)
    (F G H : X → X → Prop) (u y : X) : Prop :=
  BSxKeep Q e o A B h j C F G H u y ∧
    ∀ t, BUSpan Q e o A B C u t → ¬ C t →
      ∃ v b x a, BUSpan Q e o A B C t v ∧ BSxPair Q e o A B h j C F G H v b x a

/-- The observations alone enforce strict descent over this C.
    Neither a prime coefficient nor any earlier chain is needed. -/
theorem bsx_free (w : rw_marked Q e o f M D P) (prime : CountPrime Q e o j)
    (step : BSxStep Q e o A B h j C F G H u y) : BUFree Q e o A B C u := by
  refine ⟨bsx_exclude w prime step.1,?_⟩
  intro t ut ct
  obtain ⟨v,b,x,a,tv,pair⟩ := step.2 t ut ct
  exact ⟨x,bu_nested tv pair.1,bsx_exclude w prime pair.2.1,
    fun xt => bsx_exclude w prime pair.2.2.1 (bu_nested xt tv)⟩

theorem bsx_step (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e j) (prime : CountPrime Q e o j)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (il : IntrinsicSum Q i e l)
    (next : BORepeat Q e o (BUCoeff Q e o A B h) l H)
    (list : BVList Q e o A B i F) (old : BUClosed Q e o A B C) :
    BSxStep Q e o A B h j C F G H u y ↔
      BPtSeen Q e o A B h j F G u y ∧ BUFree Q e o A B C u := by
  refine ⟨fun step => ⟨step.1.1,bsx_free w prime step⟩,?_⟩
  rintro ⟨seen,free⟩
  have keep := bsx_keep (x:=u) (y:=y) w two prime hA hB mask nh path il next list old
  refine ⟨keep.mpr ⟨seen,free.1⟩,?_⟩
  intro t ut ct
  have pt := (bpt_recover w two prime hA hB seen).1
  have live := (bu_span w old ⟨y,pt⟩).1 t ut
  obtain ⟨r,hr,all⟩ := bsx_room w two prime hA hB mask nh path list old live (bu_replace free ut ct)
  obtain ⟨v,b,_,tv,cv,_,_,vis,_⟩ := all r r hr hr
  have fv := bu_replace free (bu_nested ut tv) cv
  obtain ⟨d,hd,room⟩ := bsx_sample w two prime hA hB mask nh path il next list old vis fv
  obtain ⟨x,a,_,pair,_⟩ := room d d hd hd
  exact ⟨v,b,x,a,tv,pair⟩

#print axioms bsx_sample
#print axioms BSxStep
#print axioms bsx_free
#print axioms bsx_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
