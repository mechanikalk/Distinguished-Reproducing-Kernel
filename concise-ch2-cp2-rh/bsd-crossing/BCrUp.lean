import BCrDown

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

/-- The same finite comparison also bounds the forward pass.
    Magnifying by four pays for the full first spacing, two squares
    of other spacings and one square of initial terms. -/
theorem bcr_up (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (small : BCrSmall Q e o G) : BCrSmall Q e o (BODiv Q e o G) := by
  intro i hi ni
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨p,two⟩ := plus e e
  obtain ⟨k,three⟩ := plus p e
  obtain ⟨a,four⟩ := plus k e
  have hp := rc_succ (count_one w) two
  have hk := rc_succ hp three
  have ha := rc_succ hk four
  obtain ⟨m,hm,ai⟩ := cd_mul w ha hi
  obtain ⟨b,hb,late⟩ := small m hm (aq_live w ai (roc_live w hk four) ni)
  obtain ⟨c,hc,early⟩ := bcr_finite w data hm hb
  obtain ⟨d,hd,after⟩ := bb_middle_after w hb hc
  refine ⟨d,hd,?_⟩
  intro n v B' s hn nn dn pass iv sq
  obtain ⟨bn,cn,_⟩ := after n dn
  have hs := count_mul w hn hn sq
  obtain ⟨u,raw⟩ := bo_exists w data (rc_null am_refl) hn
  obtain ⟨x,_,ps⟩ := cd_mul w hp hs
  obtain ⟨z,_,cz⟩ := cd_mul w hc hn
  obtain ⟨y,xz⟩ := plus x z
  have earlier : ∀ q b' j t l h, rc_count Q e o q → Smaller Q e o q n →
      BOScan Q e o G o q b' → am_mul Q e o q q j → am_mul Q e o k j t →
      IntrinsicSum Q t c l → am_mul Q e o m b' h → Box Q e o h l := by
    intro q b' j t l h hq _ read qq kj tc mb
    have hj := count_mul w hq hq qq
    have ht := count_mul w hk hj kj
    rcases hs_row_cases w q o with qo|nq
    · have ho := (am_zero w mb).mpr (.inr (bk_empty w qo read))
      exact ⟨o,rc_null am_refl,⟨l,count_add w ht hc tc,(grp.reversible.toProbeSum.zero
        (ra_origin w) l).1⟩,.inl ho⟩
    obtain ⟨r,hr,qb|bq⟩ := rc_distance w hq hb
    · exact be_extent w ⟨t,ht,an_swap w tc⟩ (early q b' h hq ⟨r,hr,qb⟩ read mb)
    have jt := be_mono w hj ⟨p,hp,an_swap w three⟩ (am_one_right w (cd_axis w hj))
      (aq_comm w kj (cd_axis w hj))
    exact be_extent w (within_trans w jt ⟨c,hc,tc⟩) (late q b' h j hq nq ⟨r,hr,bq⟩ read mb qq)
  obtain ⟨r,t,ur,mt,box⟩ := bcr_cost w data hn nn hm (count_one w) two three hc
    sq ps cz xz raw pass earlier
  obtain ⟨R',_,ks⟩ := cd_mul w hk hs
  obtain ⟨V',_,as'⟩ := cd_mul w ha hs
  obtain ⟨U',mu,_⟩ := am_total w (cd_axis w hm) u
  obtain ⟨Y',ay,_⟩ := am_total w (cd_axis w ha) B'
  have zs := be_mono w hn cn (aq_comm w cz (cd_axis w hn)) sq
  have yR := bds_harmonic_add w (bo_inside w) zs xz
    (ad_right w grp three ps am_one_left ks)
  exact be_drop w ha (roc_live w hk four) hs
    (whole_mul w (.inl hi) (bo_signed w (bo_repeat_data w data) pass) iv) ay as'
    (be_plus w (be_extent w yR box) (late n u U' s hn nn bn raw mu sq)
      (ag_distrib w (an_swap w ur) mt mu (am_compose w ai iv ay))
      (ad_right w grp four ks am_one_left as'))

/-- On first totals the square test does not change with depth. -/
theorem bcr_same (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (path : BORepeat Q e o F i G) :
    BCrSmall Q e o F ↔ BCrSmall Q e o G := by
  refine (path (fun _ H => BOData Q e o H ∧ (BCrSmall Q e o F ↔ BCrSmall Q e o H))
    (fun _ _ => ⟨data,Iff.rfl⟩) ?_).2
  rintro _ _ _ ⟨src,eq⟩ _
  exact ⟨bo_repeat_data w src,eq.trans ⟨bcr_up w src,bcr_down w src⟩⟩

#print axioms bcr_up
#print axioms bcr_same
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
