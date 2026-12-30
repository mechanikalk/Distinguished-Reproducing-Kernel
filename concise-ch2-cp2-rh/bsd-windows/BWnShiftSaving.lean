import BWnShiftPower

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
variable {F G R : X → X → Prop} {A B h g : X}

/-- Pay for the extra i+1 predecessors with half the original saving.
    The magnification changes from d+1 to 2(d+1). -/
theorem bwn_shift_saving (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    ∃ d s, rc_count Q e o d ∧ ¬ SameRow Q d o ∧ IntrinsicSum Q d e s ∧
      BVOutside Q e o (fun p => ∀ k m x y z, rpow_at Q e o p k m → ¬ SameRow Q k o →
        G m x → am_mul Q e o s x y → am_mul Q e o d m z → Box Q e o y z) := by
  have hh := ((bu_mask w hA hB).2 h mask).1
  have law := bu_law w hA hB hh
  have src := bu_data w law
  have hi := (bo_layer w src path).1
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨d,s,hd,_,ds,save⟩ := bcv_saving w hA hB mask nh
  have hs := rc_succ hd ds
  obtain ⟨u,dd⟩ := plus d d
  obtain ⟨v,uv⟩ := plus u e
  have hv := rc_succ (count_add w hd hd dd) uv
  have nv := roc_live w (count_add w hd hd dd) uv
  obtain ⟨t,ss⟩ := plus s s
  have vt := defect_assoc w (an_swap w (az_rotate w dd ds uv)) ds ss
  have ht := rc_succ hv vt
  obtain ⟨j,ej⟩ := plus e i
  obtain ⟨q,hq,tj⟩ := cd_mul w ht (count_add w (count_one w) hi ej)
  obtain ⟨g,hg,ng,cover⟩ := count_common_multiple w hq
  refine ⟨v,t,hv,nv,vt,bv_map (bv_join w save
    (bv_join w (bv_keep hh nh) (bv_keep hg ng))) ?_⟩
  rintro p hp ⟨gain,keep,miss⟩
  obtain ⟨l,hl,_,ql⟩ := (bds_bound w (.inl hp.1) hq).resolve_right
    (fun small => miss (cover p hp.1 hp.2.1 small))
  obtain ⟨a,pa⟩ := src.1 p hp.1 hp.2.1
  obtain ⟨b,hb,_,sgn⟩ := bgr_initial w hA hB hh hp.1 hp.2.1 pa
  obtain ⟨x,sa,_⟩ := am_total w (cd_axis w hs) a
  obtain ⟨y,_,dp⟩ := cd_mul w hd hp.1
  obtain ⟨z,_,sb⟩ := cd_mul w hs hb
  have box := gain p a x y hp.1 hp.2.1 (cd_self w hp.1) pa sa dp
  have low : Within Q e o z y := by
    rcases sgn with eq|neg
    · exact bk_upper w (bo_box w (am_congr w sa sb am_refl eq) box)
    exact bk_upper w (be_neg w (an_swap w (ag_distrib w neg sb sa
      (am_zero_right w (cd_axis w hs)))) box)
  obtain ⟨r,br⟩ := plus b e
  obtain ⟨c,ri⟩ := plus r i
  have hc := count_add w (rc_succ hb br) hi ri
  obtain ⟨B',_,tb⟩ := cd_mul w ht hb
  obtain ⟨C',_,tc⟩ := cd_mul w ht hc
  obtain ⟨U',_,up⟩ := cd_mul w (count_add w hd hd dd) hp.1
  obtain ⟨V',_,vp⟩ := cd_mul w hv hp.1
  have main := bds_harmonic_add w low low (ad_right w grp ss sb sb tb)
    (ad_right w grp dd dp dp up)
  have cost := bds_harmonic_add w main (show Within Q e o q p from ⟨l,hl,ql⟩)
    (ag_distrib w (az_rotate w br ej ri) tb tj tc)
    (ad_right w grp uv up am_one_left vp)
  obtain ⟨P',_,tp⟩ := cd_mul w ht hp.1
  have cp := be_order w ht (roc_live w hv vt) hc hp.1 tc tp
    (within_trans w cost (be_mono w hp.1 ⟨e,count_one w,vt⟩
      (aq_comm w vp (cd_axis w hp.1)) (aq_comm w tp (cd_axis w hp.1))))
  have mid := bwn_shift_middle w law hp keep pa path hb br ri ⟨b,hb,bo_inside w,sgn⟩ cp
  intro k m X' Y' Z'
  exact bwn_shift_power w hp hc ht tc vp cost mid

#print axioms bwn_shift_saving
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
