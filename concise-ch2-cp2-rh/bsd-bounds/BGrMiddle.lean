import BGrBase

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P F G : X → X → Prop}
variable {e o f A B h a b d i p r s : X}

/-- At consecutive powers d and p d, keep the bound d at the first
    power and the finer bound r d at the second. -/
def BGrMiddle (Q : X → X → Prop) (e o p r : X) (F : X → X → Prop) : Prop :=
  ∀ k d, rpow_at Q e o p k d →
    (∀ x, F d x → Box Q e o x d) ∧
    ∀ m y t, am_mul Q e o p d m → F m y → am_mul Q e o r d t → Box Q e o y t

theorem bgr_middle_unit (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (unit : F e e) (de : SameRow Q d e) :
    ∀ x, F d x → Box Q e o x d := by
  intro x dx
  have ex := data.2.2 e d e x (count_one w) (am_one_live w) (am_rev de) unit dx
  exact ⟨e,count_one w,⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev de)⟩,
    .inl (am_rev ex)⟩

/-- The two terms in the column recurrence at p m have bounds b m
    and m. The second term reads the coefficient at the previous power. -/
theorem bgr_middle_start (w : rw_marked Q e o f M D P)
    (law : BULaw Q e o (BULocal Q e o A B h)) (hp : CountPrime Q e o p)
    (keep : ¬ CountDvd Q e o p h) (fp : BUCoeff Q e o A B h p a)
    (hb : rc_count Q e o b) (br : IntrinsicSum Q b e r)
    (rp : Within Q e o r p) (bound : Box Q e o a b) :
    BGrMiddle Q e o p r (BUCoeff Q e o A B h) := by
  let F := BUCoeff Q e o A B h
  have data := bu_data w law
  have hr := rc_succ hb br
  intro k d power
  refine rpow_induct power (fun _ l => (∀ x, F l x → Box Q e o x l) ∧
    ∀ m y t, am_mul Q e o p l m → F m y → am_mul Q e o r l t → Box Q e o y t) ?_ ?_
  · intro _ l _ le
    refine ⟨bgr_middle_unit w data (bu_start am_refl am_refl) le,?_⟩
    intro m y t pl my rl
    have pm := am_congr w (am_one_right w (cd_axis w hp.1)) pl am_refl (am_rev le)
    have rt := am_congr w (am_one_right w (cd_axis w hr)) rl am_refl (am_rev le)
    exact be_extent w ⟨e,count_one w,(ag_rows w am_refl am_refl rt).mp br⟩
      (bo_box w (data.2.2 p m a y hp.1 hp.2.1 pm fp my) bound)
  rintro j _ l m prev ⟨old,step⟩ _ pl
  obtain ⟨hl,nl⟩ := tally_input w ((multiplicity_power w hp prev p).1 am_refl)
  have hm := count_mul w hp.1 hl pl
  obtain ⟨q,_,rl⟩ := cd_mul w hr hl
  have qm := be_mono w hl rp (aq_comm w rl (cd_axis w hl)) (aq_comm w pl (cd_axis w hl))
  have mid : ∀ y, F m y → Box Q e o y m :=
    fun y my => be_extent w qm (step m y q pl my rl)
  refine ⟨mid,?_⟩
  intro n z t pm nz rm
  obtain ⟨x,lx⟩ := data.1 l hl nl
  obtain ⟨y,my⟩ := data.1 m hm (aq_live w pl hp.2.1 nl)
  obtain ⟨u,v,px,ay,zu⟩ := be_column_pair w law hp keep fp hl pl pm lx my nz
  obtain ⟨c,_,bm⟩ := cd_mul w hb hm
  exact bq_box_diff w (bq_box_mul w bound (mid y my) ay bm)
    (bq_box_mul w (be_self w hp.1) (old x lx) px pl) zu
    (ad_right w (an_group w) br bm am_one_left rm)

/-- The new value at p d contains the new value at d once, in addition
    to the old reading at p d. Its bound increases from r d to (r+1)d. -/
theorem bgr_middle_pass (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (unit : F e e) (hp : CountPrime Q e o p)
    (hr : rc_count Q e o r) (rs : IntrinsicSum Q r e s) (sp : Within Q e o s p)
    (old : BGrMiddle Q e o p r F) : BGrMiddle Q e o p s (BODiv Q e o F) := by
  let H := BODiv Q e o F
  have next := bo_repeat_data w data
  have one : H e e := bo_initial w (cd_self w (count_one w)) unit
  have grow : ∀ k d, rpow_at Q e o p k d → (∀ x, H d x → Box Q e o x d) →
      ∀ m y t, am_mul Q e o p d m → H m y → am_mul Q e o s d t → Box Q e o y t := by
    intro k d pow small m y t pd my sd
    obtain ⟨hd,nd⟩ := tally_input w ((multiplicity_power w hp pow p).1 am_refl)
    obtain ⟨x,dx⟩ := next.1 d hd nd
    obtain ⟨v,mv⟩ := data.1 m (count_mul w hp.1 hd pd) (aq_live w pd hp.2.1 nd)
    obtain ⟨u,_,rd⟩ := cd_mul w hr hd
    exact be_plus w ((old k d pow).2 m v u pd mv rd) (small x dx)
      (an_swap w (bv_power w data hp pow pd dx mv my))
      (ad_right w (an_group w) rs rd am_one_left sd)
  intro k d power
  have now : ∀ x, H d x → Box Q e o x d := by
    refine rpow_induct power (fun _ l => ∀ x, H l x → Box Q e o x l)
      (fun _ _ _ le => bgr_middle_unit w next one le) ?_
    intro j _ l m prev ih _ pl y my
    have hl := (tally_input w ((multiplicity_power w hp prev p).1 am_refl)).1
    obtain ⟨u,_,sl⟩ := cd_mul w (rc_succ hr rs) hl
    exact be_extent w (be_mono w hl sp (aq_comm w sl (cd_axis w hl))
      (aq_comm w pl (cd_axis w hl))) (grow j l prev ih m y u pl my sl)
  exact ⟨now,grow k d power now⟩

theorem bgr_middle (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (fp : BUCoeff Q e o A B h p a)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hb : rc_count Q e o b) (br : IntrinsicSum Q b e r)
    (ri : IntrinsicSum Q r i p) (bound : Box Q e o a b) : BGrPower Q e o p G := by
  have law := bu_law w hA hB hh
  have run : BOData Q e o G ∧ G e e ∧ ∃ c, rc_count Q e o c ∧
      IntrinsicSum Q r i c ∧ (Within Q e o c p → BGrMiddle Q e o p c G) := by
    refine path (fun j H => BOData Q e o H ∧ H e e ∧ ∃ c, rc_count Q e o c ∧
      IntrinsicSum Q r j c ∧ (Within Q e o c p → BGrMiddle Q e o p c H)) ?_ ?_
    · intro j jo
      exact ⟨bu_data w law,bu_start am_refl am_refl,r,rc_succ hb br,
        (rc_add_zero w jo).mpr am_refl,
        fun rp => bgr_middle_start w law hp keep fp hb br rp bound⟩
    rintro j l H ⟨data,unit,c,hc,rj,ih⟩ jl
    obtain ⟨s,cs⟩ := (an_group w).reversible.toProbeSum.total c e
    exact ⟨bo_repeat_data w data,bo_initial w (cd_self w (count_one w)) unit,
      s,rc_succ hc cs,az_rotate w rj jl cs,fun sp => bgr_middle_pass w data unit hp hc cs sp
        (ih (within_trans w ⟨e,count_one w,cs⟩ sp))⟩
  obtain ⟨_,_,c,_,rc,last⟩ := run
  have cp := (an_group w).single rc ri
  have result := last ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr cp⟩
  exact fun k d x power => (result k d power).1 x

#print axioms BGrMiddle
#print axioms bgr_middle_unit
#print axioms bgr_middle_start
#print axioms bgr_middle_pass
#print axioms bgr_middle
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
