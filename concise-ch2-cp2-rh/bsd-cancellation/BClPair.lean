import BClAt
import BClCenter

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

/-- Two existing readings at the same prime of the same layer. -/
def BClCheck (Q : X → X → Prop) (e o A B h : X) (G : X → X → Prop) (x y p : X) : Prop :=
  BLongAt Q e o A B (BVInsert Q (fun _ _ => False) x y) G p ∧
    BCnMark Q e o A B h e (BVInsert Q (fun _ _ => False) x y) G p

theorem bcl_check (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (pt : BUPoint Q e o A B x y)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) e G) :
    BVOutside Q e o (BClCheck Q e o A B h G x y) := by
  have start := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  have list := bv_insert (bv_empty am_refl) start pt (fun _ _ bad => False.elim bad)
  exact bv_join w (broot_one w hA hB mask nh pt path) (bcl_marks w hA hB mask nh path list)

/-- A free point and a dependent point on one cubic. Both pass
    the two mark tests at the very same primes giving cancellation.
    Their remaining counts agree, their position readings differ. -/
def BClPair (Q : X → X → Prop) (e o : X) : Prop :=
  ∃ n B h x y a, IntrinsicSum Q e e n ∧ hs_cube Q e o n B ∧
    Whole Q e o B ∧ BUMask Q e o o B h ∧ ¬ SameRow Q h o ∧
    BUPoint Q e o o B x y ∧ BUFree Q e o o B (fun _ => False) x ∧
    BUPoint Q e o o B a o ∧ ¬ BUFree Q e o o B (fun _ => False) a ∧
    BUIndependent Q e o o B e ∧ (∃ G, BORepeat Q e o (BUCoeff Q e o o B h) e G) ∧
    ∀ G, BORepeat Q e o (BUCoeff Q e o o B h) e G →
      BCnSample Q e o (BUCoeff Q e o o B h) G e ∧
      ∀ t, rc_count Q e o t → ¬ SameRow Q t o →
        ∃ p, CountPrime Q e o p ∧ ¬ CountDvd Q e o p t ∧ ¬ CountDvd Q e o p h ∧
          BUCoeff Q e o o B h p o ∧ BClAt Q e o (BUCoeff Q e o o B h) p ∧
          BClCheck Q e o o B h G x y p ∧ BClCheck Q e o o B h G a o p ∧
          ∃ b c u v, BARead Q e o o B p (BVInsert Q (fun _ _ => False) x y) b u ∧
            BARead Q e o o B p (BVInsert Q (fun _ _ => False) a o) c v ∧
            SameRow Q b c ∧ ¬ SameRow Q u v

theorem bcl_both (w : rw_marked Q e o f M D P)
    (root : BRootResult Q e o K L) : BClPair Q e o := by
  obtain ⟨_,n,_,B,h,x,y,a,_,_,_,two,cube,_,mask,nh,_,_,_,_,pt,free,stop,no,first,_,
    both,supply,_⟩ := root.2.2
  have zero : Whole Q e o o := .inl (rc_null am_refl)
  have hB := bp_whole_cube w (.inl (rc_succ (count_one w) two)) cube
  refine ⟨n,B,h,x,y,a,two,cube,hB,mask,nh,pt,free,stop,no,first,supply,?_⟩
  intro G path
  refine ⟨bcl_sample w zero hB mask nh path,?_⟩
  intro t ht nt
  have joint := bv_join w both (bv_join w (bcl_check w zero hB mask nh pt path)
    (bcl_check w zero hB mask nh stop path))
  obtain ⟨p,hp,miss,keep,blank,⟨⟨b,c,u,v,one,two',same,diff,_⟩,left,right⟩,loss⟩ :=
    bcl_select w zero hB mask nh (.inl am_refl) _ joint t ht nt
  exact ⟨p,hp,miss,keep,blank,loss,left,right,b,c,u,v,one,two',same,diff⟩

#print axioms BClCheck
#print axioms bcl_check
#print axioms BClPair
#print axioms bcl_both
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
