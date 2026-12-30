import BGrInitial

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P G : X → X → Prop}
variable {e o f A B h i b c : X}

/-- One multiple bounds the readings at every prime power, including the unit. -/
def BGrLocal (Q : X → X → Prop) (e o c : X) (G : X → X → Prop) : Prop :=
  ∀ p k d x r, CountPrime Q e o p → rpow_at Q e o p k d →
    G d x → am_mul Q e o c d r → Box Q e o x r

/-- At the next power p d, the accumulated sum through d costs at most
    2 c d, which fits in c p d. The new term also fits in c p d. -/
theorem bgr_local_pass (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (unit : G e e) (hc : rc_count Q e o c) (nc : ¬ SameRow Q c o)
    (cc : IntrinsicSum Q c c b) (bound : BGrLocal Q e o c G) :
    BGrLocal Q e o b (BODiv Q e o G) := by
  have next := bo_repeat_data w data
  have hb := count_add w hc hc cc
  intro p k d x r hp power dx br
  obtain ⟨q,two⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨l,_,cp⟩ := cd_mul w hc hp.1
  have bl := be_mono w hc (bh_two w two hp.1 hp.2.1 hp.2.2.1)
    (aq_comm w ((ri_double w two).mpr cc) (cd_axis w hc)) cp
  refine rpow_induct power (fun _ a => ∀ y t, BODiv Q e o G a y →
    am_mul Q e o b a t → Box Q e o y t) ?_ ?_ x r dx br
  · intro _ a _ ae y t ay bt
    have ey := next.2.2 e a e y (count_one w) (am_one_live w) (am_rev ae)
      (bo_initial w (cd_self w (count_one w)) unit) ay
    have eq := am_congr w (am_one_right w (cd_axis w hb)) bt am_refl (am_rev ae)
    have ct : Within Q e o c t := ⟨c,hc,(ag_rows w am_refl am_refl eq).mp cc⟩
    exact ⟨e,count_one w,within_trans w (be_pos w hc nc) ct,.inl (am_rev ey)⟩
  intro j s a z prev ih js pa y t zy bt
  obtain ⟨ha,na⟩ := tally_input w ((multiplicity_power w hp prev p).1 am_refl)
  have hz := count_mul w hp.1 ha pa
  obtain ⟨u,au⟩ := next.1 a ha na
  obtain ⟨v,zv⟩ := data.1 z hz (aq_live w pa hp.2.1 na)
  obtain ⟨m,_,ba⟩ := cd_mul w hb ha
  obtain ⟨n,_,cz⟩ := cd_mul w hc hz
  have mn := be_mono w ha bl (aq_comm w ba (cd_axis w ha))
    (aq_comm w (am_compose w cp pa cz) (cd_axis w ha))
  exact be_plus w (be_extent w mn (ih u m au ba))
    (bound p s z v n hp (rpow_succ prev js pa) zv cz)
    (bv_power w data hp prev pa au zv zy) (ad_right w (an_group w) cc cz cz bt)

theorem bgr_local (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    ∃ c, rc_count Q e o c ∧ ¬ SameRow Q c o ∧ BGrLocal Q e o c G := by
  refine (path (fun _ H => BOData Q e o H ∧ H e e ∧
    ∃ c, rc_count Q e o c ∧ ¬ SameRow Q c o ∧ BGrLocal Q e o c H) ?_ ?_).2.2
  · intro _ _
    refine ⟨bu_data w (bu_law w hA hB hh),bu_start am_refl am_refl,
      e,count_one w,am_one_live w,?_⟩
    intro p k d x r hp power dx er
    obtain ⟨hd,nd⟩ := tally_input w ((multiplicity_power w hp power p).1 am_refl)
    have dr := am_congr w am_one_left er am_refl am_refl
    exact be_extent w ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr dr⟩
      (bgr_initial w hA hB hh hd nd dx)
  rintro _ _ H ⟨data,one,c,hc,nc,old⟩ _
  obtain ⟨b,cc⟩ := (an_group w).reversible.toProbeSum.total c c
  have nb : ¬ SameRow Q b o := fun bo => nc (ro_proper w (roc_nonnegative w hc)
    (roc_nonnegative w hc) ((ag_rows w am_refl am_refl bo).mp cc)).1
  exact ⟨bo_repeat_data w data,bo_initial w (cd_self w (count_one w)) one,
    b,count_add w hc hc cc,nb,bgr_local_pass w data one hc nc cc old⟩

#print axioms BGrLocal
#print axioms bgr_local_pass
#print axioms bgr_local
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
