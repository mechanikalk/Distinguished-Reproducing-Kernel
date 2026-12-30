import BPgReturn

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

/-- Double the original saving and spend one copy of the prime on
    the unit correction. The same pair of successive counts works
    for every prime beyond the common finite exclusion. -/
theorem bmv_saving (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o) :
    ∃ d s, rc_count Q e o d ∧ ¬ SameRow Q d o ∧ IntrinsicSum Q d e s ∧
      BVOutside Q e o (fun p => ¬ CountDvd Q e o p h ∧
        ∀ a, BUCoeff Q e o A B h p a → ∃ r v x y, rc_count Q e o r ∧
          Box Q e o a r ∧ IntrinsicSum Q r e v ∧ am_mul Q e o s v x ∧
          am_mul Q e o d p y ∧ Within Q e o x y) := by
  have hh := ((bu_mask w hA hB).2 h mask).1
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨u,t,hu,_,ut,save⟩ := bcv_saving w hA hB mask nh
  have ht := rc_succ hu ut
  obtain ⟨m,uu⟩ := plus u u
  have hm := count_add w hu hu uu
  obtain ⟨d,md⟩ := plus m e
  have hd := rc_succ hm md
  obtain ⟨s,tt⟩ := plus t t
  have ds := defect_assoc w (an_swap w (az_rotate w uu ut md)) ut tt
  have hs := rc_succ hd ds
  obtain ⟨g,hg,ng,cover⟩ := count_common_multiple w hs
  refine ⟨d,s,hd,roc_live w hm md,ds,bv_map
    (bv_join w save (bv_join w (bv_keep hh nh) (bv_keep hg ng))) ?_⟩
  rintro p hp ⟨gain,keep,miss⟩
  refine ⟨keep,?_⟩
  intro a pa
  obtain ⟨l,hl,_,sl⟩ := (bds_bound w (.inl hp.1) hs).resolve_right
    (fun small => miss (cover p hp.1 hp.2.1 small))
  obtain ⟨r,hr,_,sign⟩ := bgr_initial w hA hB hh hp.1 hp.2.1 pa
  obtain ⟨b,_,tr⟩ := cd_mul w ht hr
  obtain ⟨c,_,up⟩ := cd_mul w hu hp.1
  have mag : BSmSize Q e o (BUCoeff Q e o A B h) p r := ⟨hr,a,pa,sign⟩
  have low := bk_upper w (bsm_charge w ht mag tr
    (fun a z read ta => gain p a z c hp.1 hp.2.1 (cd_self w hp.1) read ta up))
  obtain ⟨v,rv⟩ := plus r e
  obtain ⟨x,_,sv⟩ := cd_mul w hs (rc_succ hr rv)
  obtain ⟨y,_,dp⟩ := cd_mul w hd hp.1
  obtain ⟨i,_,sr⟩ := cd_mul w hs hr
  obtain ⟨j,_,mp⟩ := cd_mul w hm hp.1
  have twice := bds_harmonic_add w low low (ad_right w grp tt tr tr sr)
    (ad_right w grp uu up up mp)
  exact ⟨r,v,x,y,hr,⟨r,hr,bo_inside w,sign⟩,rv,sv,dp,
    bds_harmonic_add w twice (show Within Q e o s p from ⟨l,hl,sl⟩)
      (ag_distrib w rv sr (am_one_right w (cd_axis w hs)) sv)
      (ad_right w grp md mp am_one_left dp)⟩

#print axioms bmv_saving
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
