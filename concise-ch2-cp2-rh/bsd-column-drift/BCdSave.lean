import BCvPowers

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
variable {F G : X → X → Prop} {A B N h : X}

/-- On a positive power a=p b, a pass adds the new reading at b.
    Double the old multiplier s. Once p ≥ 2s that addition costs at
    most a, leaving a saving of one unit in the doubled multiplier. -/
theorem bcd_save_step (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (hp : CountPrime Q e o p)
    (small : BGrPower Q e o p (BODiv Q e o F))
    (hd : rc_count Q e o d) (ds : IntrinsicSum Q d e s)
    (dc : IntrinsicSum Q d s c) (st : IntrinsicSum Q s s t)
    (tp : Within Q e o t p)
    (old : ∀ k a x y z, rpow_at Q e o p k a → ¬ SameRow Q k o → F a x →
      am_mul Q e o s x y → am_mul Q e o d a z → Box Q e o y z)
    (pow : rpow_at Q e o p k a) (nk : ¬ SameRow Q k o)
    (ax : BODiv Q e o F a x) (tx : am_mul Q e o t x y) (ca : am_mul Q e o c a z) :
    Box Q e o y z := by
  have grp := an_group w
  have hs := rc_succ hd ds
  have ht := count_add w hs hs st
  obtain ⟨i,b,pb,_,ba⟩ := (rpow_cases pow).resolve_left (fun bad => nk bad.1)
  obtain ⟨hb,nb⟩ := tally_input w ((multiplicity_power w hp pb p).1 am_refl)
  obtain ⟨ha,na⟩ := tally_input w ((multiplicity_power w hp pow p).1 am_refl)
  obtain ⟨u,bu⟩ := (bo_repeat_data w data).1 b hb nb
  obtain ⟨v,av⟩ := data.1 a ha na
  obtain ⟨m,tu,_⟩ := am_total w (cd_axis w ht) u
  obtain ⟨n,tv,_⟩ := am_total w (cd_axis w ht) v
  obtain ⟨l,sv,_⟩ := am_total w (cd_axis w hs) v
  obtain ⟨q,_,tb⟩ := cd_mul w ht hb
  obtain ⟨r,_,da⟩ := cd_mul w hd ha
  obtain ⟨g,dd⟩ := grp.reversible.toProbeSum.total d d
  obtain ⟨j,_,ga⟩ := cd_mul w (count_add w hd hd dd) ha
  have qa := be_mono w hb tp (aq_comm w tb (cd_axis w hb)) (aq_comm w ba (cd_axis w hb))
  have first := be_extent w qa (bq_box_mul w (be_self w ht) (small i b u pb bu) tu tb)
  have gain := old k a v l r pow nk av sv da
  have second := be_plus w gain gain (ad_right w grp st sv sv tv) (ad_right w grp dd da da ga)
  exact be_plus w second first (an_swap w (ag_distrib w (bv_power w data hp pb ba bu av ax) tu tv tx))
    (ad_right w grp (defect_assoc w dd ds dc) ga am_one_left ca)

/-- Each prescribed layer has one saving, uniform in the exponent and
    the prime off a single finite exclusion. No point or sign is given. -/
theorem bcd_save (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    ∃ d s, rc_count Q e o d ∧ ¬ SameRow Q d o ∧ IntrinsicSum Q d e s ∧
      BVOutside Q e o (fun p => ∀ k a x y z, rpow_at Q e o p k a → ¬ SameRow Q k o →
        G a x → am_mul Q e o s x y → am_mul Q e o d a z → Box Q e o y z) := by
  refine (path (fun j H => BORepeat Q e o (BUCoeff Q e o A B h) j H ∧
    ∃ d s, rc_count Q e o d ∧ ¬ SameRow Q d o ∧ IntrinsicSum Q d e s ∧
      BVOutside Q e o (fun p => ∀ k a x y z, rpow_at Q e o p k a → ¬ SameRow Q k o →
        H a x → am_mul Q e o s x y → am_mul Q e o d a z → Box Q e o y z)) ?_ ?_).2
  · intro j jo
    obtain ⟨d,s,hd,nd,ds,save⟩ := bcv_saving w hA hB mask nh
    refine ⟨bo_begin jo,d,s,hd,nd,ds,bv_map save ?_⟩
    intro p hp good k a x y z pow nk
    have read := (multiplicity_power w hp pow p).1 am_refl
    obtain ⟨ha,na⟩ := tally_input w read
    exact good a x y z ha na ((multiplicity_support w hp read).mpr nk)
  rintro a b H ⟨prev,d,s,hd,_,ds,save⟩ ab
  have next := bo_more prev ab
  have data := (bo_layer w (bu_reading w hA hB mask).1 prev).2
  have plus := (an_group w).reversible.toProbeSum.total
  have hs := rc_succ hd ds
  obtain ⟨c,dc⟩ := plus d s
  obtain ⟨t,st⟩ := plus s s
  obtain ⟨g,dd⟩ := plus d d
  have nc := roc_live w (count_add w hd hd dd) (defect_assoc w dd ds dc)
  have ht := count_add w hs hs st
  obtain ⟨m,hm,nm,cover⟩ := count_common_multiple w ht
  refine ⟨next,c,t,count_add w hd hs dc,nc,bp_swap w ds st dc,
    bv_map (bv_join w save (bv_join w (bcv_powers w hA hB mask nh next) (bv_keep hm nm))) ?_⟩
  rintro p hp ⟨old,⟨small,_⟩,miss⟩ k u x y z pow nk read tx cu
  obtain ⟨l,hl,_,tl⟩ := (bds_bound w (.inl hp.1) ht).resolve_right
    (fun pt => miss (cover p hp.1 hp.2.1 pt))
  exact bcd_save_step w data hp small hd ds dc st ⟨l,hl,tl⟩ old pow nk read tx cu

#print axioms bcd_save_step
#print axioms bcd_save
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
