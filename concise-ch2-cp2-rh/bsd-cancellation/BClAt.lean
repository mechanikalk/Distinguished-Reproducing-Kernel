import BClOften
import BClDilation
import BClAxis
import BClZero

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

/-- Both layers are measured at the square of this prime.
    The relative bound is fixed by that very same square. -/
def BClAt (Q : X → X → Prop) (e o : X) (F : X → X → Prop) (p : X) : Prop :=
  ∃ d r l q L', am_mul Q e o p p d ∧ IntrinsicSum Q e e r ∧
    am_mul Q e o r d l ∧ am_mul Q e o l l q ∧ am_mul Q e o l q L' ∧
    rc_count Q e o L' ∧ ¬ SameRow Q L' o ∧
    (∀ m n x y, rc_count Q e o m → ¬ SameRow Q m o → am_mul Q e o d m n →
      F m x → F n y → ∃ u, am_mul Q e o p x u ∧ IntrinsicSum Q u y o) ∧
    BClFlip Q e o F d ∧
    (∃ K', rc_count Q e o K' ∧ ¬ SameRow Q K' o ∧ BClOften Q e o F K' L') ∧
    ∀ G, BORepeat Q e o F e G → BClFlip Q e o G d ∧ BClFraction Q e o G L'

theorem bcl_at (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (blank : BUCoeff Q e o A B h p o) :
    BClAt Q e o (BUCoeff Q e o A B h) p := by
  obtain ⟨d,hd,pp⟩ := cd_mul w hp.1 hp.1
  have nd := aq_live w pp hp.2.1 hp.2.1
  obtain ⟨r,two⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨l,hl,td⟩ := cd_mul w (rc_succ (count_one w) two) hd
  have nl := aq_live w td (ri_two_live w two) nd
  obtain ⟨q,hq,dd⟩ := cd_mul w hl hl
  obtain ⟨L',hL,dq⟩ := cd_mul w hl hq
  have base := bcl_base w hA hB mask hp keep blank pp
  refine ⟨d,r,l,q,L',pp,two,td,dd,dq,hL,aq_live w dq nl (aq_live w dd nl nl),
    bcl_flip w hA hB mask hp keep blank pp,base,
    bcl_often w hA hB mask nh hd nd two td dd dq base,?_⟩
  intro G path
  have one := bcl_one w hA hB mask hp keep blank pp path
  exact ⟨one,bcl_fraction w hA hB mask nh hd nd two td dd dq path one⟩

/-- A single retained prime meets every imposed cofinite condition
    at once. The support t can additionally exclude any earlier choices. -/
theorem bcl_select (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o) :
    (SameRow Q A o ∨ SameRow Q B o) →
      ∀ U, BVOutside Q e o U → ∀ t, rc_count Q e o t → ¬ SameRow Q t o →
        ∃ p, CountPrime Q e o p ∧ ¬ CountDvd Q e o p t ∧ ¬ CountDvd Q e o p h ∧
          BUCoeff Q e o A B h p o ∧ U p ∧ BClAt Q e o (BUCoeff Q e o A B h) p := by
  intro axis U good t ht nt
  obtain ⟨m,hm,nm,all⟩ := bv_join w good (bv_keep ht nt)
  have fresh : ∃ p, CountPrime Q e o p ∧ ¬ CountDvd Q e o p m ∧
      ¬ CountDvd Q e o p h ∧ BUCoeff Q e o A B h p o := by
    rcases axis with az|bz
    · exact bcl_axis w hA hB mask nh az hm nm
    exact bcl_blank w hA hB mask nh bz hm nm
  obtain ⟨p,hp,pm,ph,blank⟩ := fresh
  obtain ⟨hit,pt⟩ := all p hp pm
  exact ⟨p,hp,pt,ph,blank,hit,bcl_at w hA hB mask nh hp ph blank⟩

#print axioms BClAt
#print axioms bcl_at
#print axioms bcl_select
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
