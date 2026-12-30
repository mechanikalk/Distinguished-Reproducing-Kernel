import BRvCross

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

/-- Every unequal pair of readings forces a strict comparison in the
    opposite direction to any proposed global ordering. -/
theorem brv_reverse (w : rw_marked Q e o f M D P)
    (lo : BOData Q e o F) (hi : BOData Q e o G)
    (first : BCnZero Q e o F) (second : BCnZero Q e o G)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (da : BOTotal Q e o F d a) (db : BOTotal Q e o G d b) (ne : ¬ SameRow Q a b) :
    ∃ i u v, rc_count Q e o i ∧ ¬ SameRow Q i o ∧ BOTotal Q e o F i u ∧
      BOTotal Q e o G i v ∧ Smaller Q e o v u := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨j,dj⟩ := plus d e
  obtain ⟨k,jk⟩ := plus j e
  have hj := rc_succ hd dj
  obtain ⟨p,hp,dk⟩ := cd_mul w hd (rc_succ hj jk)
  obtain ⟨m,hm,jp⟩ := cd_mul w hj hp
  have nm := aq_live w jp (roc_live w hd dj) (aq_live w dk nd (roc_live w hj jk))
  obtain ⟨r,mm⟩ := plus m m
  obtain ⟨h,rm⟩ := plus r m
  have hr := count_add w hm hm mm
  have hh := count_add w hr hm rm
  have nh := (ro_rise w (roc_nonnegative w hr) ⟨roc_nonnegative w hm,nm⟩ rm).2
  obtain ⟨A,hA,left⟩ := first h hh nh
  obtain ⟨B,hB,right⟩ := second h hh nh
  obtain ⟨c,hc,after⟩ := bb_middle_after w hA hB
  obtain ⟨n,cd⟩ := plus c d
  have hn := count_add w hc hd cd
  have nn := (ro_rise w (roc_nonnegative w hc) ⟨roc_nonnegative w hd,nd⟩ cd).2
  obtain ⟨An,Bn,_⟩ := after n ⟨d,hd,cd⟩
  rcases brv_search w lo hi hn with ⟨i,u,v,hi',ni,_,iu,iv,vu⟩|le
  · exact ⟨i,u,v,hi',ni,iu,iv,vu⟩
  obtain ⟨l,hl,nl,cover⟩ := bcn_mass_cover w hn
  obtain ⟨s,t,g,obs₁,obs₂,hg,sg,lower⟩ :=
    brv_compare w lo hi le hd nd da db ne dj jk dk jp hn cover
  obtain ⟨x,hs,_⟩ := am_total w (cd_axis w hh) s
  obtain ⟨y,ht,_⟩ := am_total w (cd_axis w hh) t
  obtain ⟨z,_,hg'⟩ := cd_mul w hh hg
  obtain ⟨u,_,mg⟩ := cd_mul w hm hg
  obtain ⟨v,_,rg⟩ := cd_mul w hr hg
  obtain ⟨L,ll⟩ := plus l l
  have lu := lower u mg ⟨c,hc,an_swap w cd⟩
  have Lv := bds_harmonic_add w lu lu ll (ad_right w grp mm mg mg rg)
  have zL := bk_upper w (bq_box_diff w (right n l t y hn nn Bn hl nl cover obs₂ ht)
    (left n l s x hn nn An hl nl cover obs₁ hs)
    (an_swap w (ag_distrib w sg hs hg' ht)) ll)
  obtain ⟨T,lL⟩ := plus l L
  have TL := within_trans w (bds_harmonic_add w lu Lv lL
    (an_swap w (ad_right w grp rm rg mg hg'))) zL
  obtain ⟨a',ha',la⟩ := be_skip w lL (grp.reversible.toProbeSum.zero (ra_origin w) L).1 TL
  exact (nl (ro_proper w (roc_nonnegative w hl) (roc_nonnegative w ha') la).1).elim

/-- With vanishing weighted sums, ordering the double totals already
    forces the two original coefficient rows to agree. -/
theorem brv_ordered (w : rw_marked Q e o f M D P)
    (lo : BOData Q e o F) (hi : BOData Q e o G)
    (first : BCnZero Q e o F) (second : BCnZero Q e o G)
    (le : ∀ n a b, rc_count Q e o n → ¬ SameRow Q n o →
      BOTotal Q e o F n a → BOTotal Q e o G n b → Within Q e o a b) :
    BOAgree Q e o F G := by
  apply (bo_total_iff w lo hi).mp
  intro d a b hd nd da db
  rcases hs_row_cases w a b with eq|ne
  · exact eq
  obtain ⟨i,u,v,hi',ni,iu,iv,z,hz,nz,vz⟩ := brv_reverse w lo hi first second hd nd da db ne
  obtain ⟨x,hx,ux⟩ := le i u v hi' ni iu iv
  obtain ⟨y,zx⟩ := (an_group w).reversible.toProbeSum.total z x
  have vy := az_rotate w vz zx ux
  have yo := (an_group w).cancel vy ((rc_add_zero w am_refl).mpr am_refl) am_refl
  exact (nz (ro_proper w (roc_nonnegative w hz) (roc_nonnegative w hx)
    ((ag_rows w am_refl am_refl yo).mp zx)).1).elim

#print axioms brv_reverse
#print axioms brv_ordered
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
