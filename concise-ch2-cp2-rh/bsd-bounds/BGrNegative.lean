import BGrBase

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f A B h p a x s r t : X}

/-- For trace −x, consecutive magnitudes u and v give the next
    magnitude xv − pu. Since pu ≤ rsu ≤ rv, it lies between sv and pv.
    The two sign choices alternate on the same column. -/
theorem bgr_negative (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (fp : BUCoeff Q e o A B h p a) (hx : rc_count Q e o x)
    (xa : IntrinsicSum Q x a o) (xp : Within Q e o x p)
    (hs : rc_count Q e o s) (hr : rc_count Q e o r) (sr : IntrinsicSum Q s r x)
    (rs : am_mul Q e o r s t) (pt : Within Q e o p t) :
    BGrAlt Q e o p s (BUCoeff Q e o A B h) := by
  have law := bu_law w hA hB hh
  have data := bu_data w law
  have grp := an_group w
  have rp := cd_axis w hp.1
  intro k d b i j power pd di bj
  refine rpow_induct power (fun _ m => ∀ n y z, am_mul Q e o p m n →
    BUCoeff Q e o A B h m y → BUCoeff Q e o A B h n z →
    ∃ u v g, rc_count Q e o u ∧ rc_count Q e o v ∧
      Within Q e o u m ∧ Within Q e o v n ∧ am_mul Q e o s u g ∧ Within Q e o g v ∧
      ((SameRow Q y u ∧ IntrinsicSum Q v z o) ∨ (IntrinsicSum Q u y o ∧ SameRow Q z v)))
    ?_ ?_ b i j pd di bj
  · intro _ m _ me n y z pm my nz
    have pn := am_congr w (am_one_right w rp) pm am_refl (am_rev me)
    have ey := data.2.2 e m e y (count_one w) (am_one_live w) (am_rev me)
      (bu_start am_refl am_refl) my
    have az := data.2.2 p n a z hp.1 hp.2.1 pn fp nz
    exact ⟨e,x,s,count_one w,hx,⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev me)⟩,
      within_trans w xp ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr pn⟩,
      am_one_right w (cd_axis w hs),⟨r,hr,sr⟩,.inl ⟨am_rev ey,(ag_rows w am_refl az am_refl).mp xa⟩⟩
  intro _ _ l m old ih _ pl n y z pm my nz
  obtain ⟨hl,nl⟩ := tally_input w ((multiplicity_power w hp old p).1 am_refl)
  obtain ⟨c,lc⟩ := data.1 l hl nl
  obtain ⟨u,v,g,hu,hv,_,vm,su,gv,sign⟩ := ih m c y pl lc my
  obtain ⟨L,R,pc,ay,zL⟩ := be_column_pair w law hp keep fp hl pl pm lc my nz
  obtain ⟨U,hU,pu⟩ := cd_mul w hp.1 hu
  obtain ⟨V,_,pv⟩ := cd_mul w hp.1 hv
  obtain ⟨T,_,rg⟩ := cd_mul w hr (count_mul w hs hu su)
  obtain ⟨I,_,rv⟩ := cd_mul w hr hv
  obtain ⟨J,hJ,sv⟩ := cd_mul w hs hv
  obtain ⟨Y,_,xv⟩ := cd_mul w hx hv
  have UT := be_mono w hu pt (aq_comm w pu (cd_axis w hu))
    (aq_comm w (am_compose w rs su rg) (cd_axis w hu))
  obtain ⟨b',hb',Ub⟩ := within_trans w UT (be_mono w hr gv rg rv)
  obtain ⟨Z,Jb⟩ := grp.reversible.toProbeSum.total J b'
  have ZU := defect_assoc w Jb (an_swap w Ub) (ad_right w grp sr sv rv xv)
  have YV := be_mono w hv xp (aq_comm w xv (cd_axis w hv)) (aq_comm w pv (cd_axis w hv))
  have Zn := within_trans w ⟨U,hU,ZU⟩ (within_trans w YV (be_mono w hp.1 vm pv pm))
  refine ⟨v,Z,J,hv,count_add w hJ hb' Jb,vm,Zn,sv,⟨b',hb',Jb⟩,?_⟩
  rcases sign with ⟨cu,vy⟩|⟨uc,yv⟩
  · have LU := am_congr w pc pu am_refl cu
    obtain ⟨_,xy,_⟩ := am_total w (cd_axis w hx) y
    have YR := grp.cancel (an_swap w (ag_distrib w vy xv xy (am_zero_right w (cd_axis w hx))))
      (ad_right w grp xa xy ay am_zero_left) am_refl
    exact .inr ⟨vy,grp.cancel (an_swap w ((ag_rows w am_refl LU am_refl).mp zL))
      (an_swap w ZU) (am_rev YR)⟩
  have UL := ag_distrib w uc pu pc (am_zero_right w rp)
  have YR := ad_right w grp xa xv (am_move w ay am_refl yv am_refl) am_zero_left
  obtain ⟨q,Zz⟩ := grp.reversible.toProbeSum.total Z z
  have qo := (rc_add_zero w am_refl).mp (bp_grid w ZU zL YR Zz UL)
  exact .inl ⟨yv,(ag_rows w am_refl am_refl qo).mp Zz⟩

#print axioms bgr_negative
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
