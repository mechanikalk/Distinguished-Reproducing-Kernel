import BYjJoint
import BAIdentify
import BAAlternative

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

/-- At one common set of primes both grid comparisons hold, the
    remaining counts agree, and the position sums differ. Even so the two
    growth tests agree, so they cannot characterize individual freeness. -/
def BYjTwo (Q : X → X → Prop) (e o A B h : X) (C : X → Prop)
    (F G : X → X → Prop) (x y z v : X) : Prop :=
  ∃ t, rc_count Q e o t ∧ ¬ SameRow Q t o ∧
    BYjObserved Q e o A B h t F G x y ∧ BYjObserved Q e o A B h t F G z v ∧
    (∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p t →
      ∃ a b u r, BARead Q e o A B p (BVInsert Q F x y) a u ∧
        BARead Q e o A B p (BVInsert Q F z v) b r ∧ SameRow Q a b ∧ ¬ SameRow Q u r) ∧
    (BYjSmall Q e o G (BYjMark Q e o t x y) ↔ BYjSmall Q e o G (BYjMark Q e o t z v)) ∧
    ¬ ((BUFree Q e o A B C x ↔ BYjSmall Q e o G (BYjMark Q e o t x y)) ∧
       (BUFree Q e o A B C z ↔ BYjSmall Q e o G (BYjMark Q e o t z v)))

theorem byj_two (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (list : BVList Q e o A B i F)
    (pt : BUPoint Q e o A B x y) (fresh : BVFresh Q F x) (free : BUFree Q e o A B C x)
    (hit : BUPoint Q e o A B z v) (new : BVFresh Q F z) (stop : ¬ BUFree Q e o A B C z)
    (apart : ¬ SameRow Q x z) : BYjTwo Q e o A B h C F G x y z v := by
  have first := bpy_step w hA hB mask nh list path pt fresh
  have second := bpy_step w hA hB mask nh list path hit new
  have sums := ba_two w hA hB list pt fresh hit new
  have hh := ((bu_mask w hA hB).2 h mask).1
  obtain ⟨t,ht,nt,all⟩ :=
    bv_join w (bv_join w (bv_keep hh nh) sums) (bv_join w first second)
  have L : BYjObserved Q e o A B h t F G x y :=
    byj_observed w hA hB mask nh path ht fun p hp ex => ⟨(all p hp ex).1.1,(all p hp ex).2.1⟩
  have R : BYjObserved Q e o A B h t F G z v :=
    byj_observed w hA hB mask nh path ht fun p hp ex => ⟨(all p hp ex).1.1,(all p hp ex).2.2⟩
  have eq := L.2.2.2.symm.trans R.2.2.2
  refine ⟨t,ht,nt,L,R,?_,eq,fun both =>
    stop (both.2.mpr (eq.mp (both.1.mp free)))⟩
  intro p hp ex
  obtain ⟨a,b,u,r,l,g,ab,same⟩ := (all p hp ex).1.2
  exact ⟨a,b,u,r,l,g,ab,fun ur => apart (same.mp ur).1⟩

/-- Given a free extension of a nonempty prefix, compare with a point
    already in its span. One exclusion works for both. Their grid sums
    differ, and the two signed growth tests are equivalent. -/
def BYjPair (Q : X → X → Prop) (e o A B h : X) (C : X → Prop)
    (F G : X → X → Prop) (x y : X) : Prop :=
  ∃ z v, BUPoint Q e o A B z v ∧ BVFresh Q F z ∧ C z ∧ ¬ BUFree Q e o A B C z ∧
    ¬ SameRow Q x z ∧ BYjTwo Q e o A B h C F G x y z v

theorem byj_pair (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (ij : IntrinsicSum Q i e j)
    (pick : BVPick Q e o A B i C F) (ni : ¬ SameRow Q i o)
    (pt : BUPoint Q e o A B x y) (free : BUFree Q e o A B C x) :
    BYjPair Q e o A B h C F G x y := by
  obtain ⟨_,z,v,hit,new,cz,apart,stop,_⟩ := ba_alternative w pick ni ij pt free
  obtain ⟨chain,list,sub⟩ := bv_forget w pick
  have closed := (bu_closed w chain).2
  have fresh : BVFresh Q F x :=
    fun a b old xa => free.1 (closed.2.1 a x (sub a b old) (am_rev xa))
  exact ⟨z,v,hit,new,cz,stop,apart,byj_two w hA hB mask nh path list pt fresh free hit new stop apart⟩

#print axioms BYjTwo
#print axioms byj_two
#print axioms BYjPair
#print axioms byj_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
