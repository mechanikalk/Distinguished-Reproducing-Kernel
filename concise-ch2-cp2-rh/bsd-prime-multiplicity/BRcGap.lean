import BHwReturn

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
variable {E₀ : X → Prop}

/-- Keep the same prime coefficient and allow two consecutive unit
    corrections before applying the common saving. -/
def BRcGap (Q : X → X → Prop) (e o A B h d s t : X) : Prop :=
  ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p t →
    ¬ CountDvd Q e o p h ∧ ∀ a, BUCoeff Q e o A B h p a →
      ∃ c b v x y, rc_count Q e o c ∧ Box Q e o a c ∧
        IntrinsicSum Q c e b ∧ IntrinsicSum Q b e v ∧
        am_mul Q e o s v x ∧ am_mul Q e o d p y ∧ Within Q e o x y

/-- Double the earlier inequality, then use one extra copy of p
    to cover the second unit. The enlarged exclusion is fixed before
    choosing the prime, its multiplicity or any cofactor. -/
theorem brc_gap (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o) :
    ∃ d s t, rc_count Q e o d ∧ ¬ SameRow Q d o ∧ IntrinsicSum Q d e s ∧
      rc_count Q e o t ∧ ¬ SameRow Q t o ∧ BRcGap Q e o A B h d s t := by
  obtain ⟨u,r,g,hu,_,ur,hg,ng,gap⟩ := bmv_gap w hA hB mask nh
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨m,uu⟩ := plus u u
  have hm := count_add w hu hu uu
  obtain ⟨d,md⟩ := plus m e
  have hd := rc_succ hm md
  obtain ⟨s,rr⟩ := plus r r
  have ds := defect_assoc w (an_swap w (az_rotate w uu ur md)) ur rr
  have hs := rc_succ hd ds
  obtain ⟨t,ht,nt,both⟩ := bv_join w (bv_keep hg ng) (bce_after w hs)
  refine ⟨d,s,t,hd,roc_live w hm md,ds,ht,nt,?_⟩
  intro p hp pt
  obtain ⟨pg,l,hl,_,sl⟩ := both p hp pt
  obtain ⟨keep,base⟩ := gap p hp pg
  refine ⟨keep,?_⟩
  intro a pa
  obtain ⟨c,b,j,k,hc,box,cb,rb,up,low⟩ := base a pa
  have hb := rc_succ hc cb
  obtain ⟨v,bv⟩ := plus b e
  obtain ⟨x,_,sv⟩ := cd_mul w hs (rc_succ hb bv)
  obtain ⟨y,_,dp⟩ := cd_mul w hd hp.1
  obtain ⟨i,_,sb⟩ := cd_mul w hs hb
  obtain ⟨n,_,mp⟩ := cd_mul w hm hp.1
  have twice := bds_harmonic_add w low low (ad_right w grp rr rb rb sb)
    (ad_right w grp uu up up mp)
  exact ⟨c,b,v,x,y,hc,box,cb,bv,sv,dp,
    bds_harmonic_add w twice (show Within Q e o s p from ⟨l,hl,sl⟩)
      (ag_distrib w bv sb (am_one_right w (cd_axis w hs)) sv)
      (ad_right w grp md mp am_one_left dp)⟩

#print axioms BRcGap
#print axioms brc_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
