import BAReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop} {F G : X → X → Prop}
variable {e o f b c j : X}

/-- One multiple of the input bounds the absolute weight at every
    prime power, including the unit. -/
def BBLocal (Q : X → X → Prop) (e o c : X) (G : X → X → Prop) : Prop :=
  ∀ p k d x r, CountPrime Q e o p → rpow_at Q e o p k d →
    BLWeight Q e o G d x → am_mul Q e o c d r → Box Q e o x r

/-- At a positive power the new weight is a difference. Both old
    weights fit the bound at the larger of the two powers. -/
theorem bb_bound_pass (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (unit : G e e) (hc : rc_count Q e o c) (nc : ¬ SameRow Q c o)
    (cd : IntrinsicSum Q c c b) (bound : BBLocal Q e o c G) :
    BBLocal Q e o b (BODiv Q e o G) := by
  have old := bl_data w data
  have next := bl_data w (bo_repeat_data w data)
  intro p k d x r hp power dx br
  refine rpow_induct power (fun _ a => ∀ y t, BLWeight Q e o (BODiv Q e o G) a y →
    am_mul Q e o b a t → Box Q e o y t) ?_ ?_ x r dx br
  · intro _ a _ ae y t ay bt
    have one := count_one w
    have ey := next.2.2 e a e y one (am_one_live w) (am_rev ae) (bl_weight_one w) ay
    have eq := am_congr w (am_one_right w (cd_axis w (count_add w hc hc cd)))
      bt am_refl (am_rev ae)
    have ct : Within Q e o c t := ⟨c,hc,(ag_rows w am_refl am_refl eq).mp cd⟩
    exact ⟨e,one,within_trans w (be_pos w hc nc) ct,.inl (am_rev ey)⟩
  intro i l a z prev _ il pa y t zy bt
  obtain ⟨ha,na⟩ := tally_input w ((multiplicity_power w hp prev p).1 am_refl)
  have hz := count_mul w hp.1 ha pa
  have nz := aq_live w pa hp.2.1 na
  obtain ⟨u,au⟩ := old.1 a ha na
  obtain ⟨v,zv⟩ := old.1 z hz nz
  obtain ⟨m,_,ca⟩ := cd_mul w hc ha
  obtain ⟨n,_,cz⟩ := cd_mul w hc hz
  have az := divisor_within w ha nz ⟨p,hp.1,aq_comm w pa (cd_axis w ha)⟩
  have small := be_extent w (be_mono w hc az ca cz) (bound p i a u m hp prev au ca)
  have large := bound p l z v n hp (rpow_succ prev il pa) zv cz
  exact bq_box_diff w large small (an_swap w (bl_power w data unit hp prev pa au zy zv))
    (ad_right w (an_group w) cd cz cz bt)

/-- Each pass doubles the previous bound, independently of p and k. -/
theorem bb_bound (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (unit : F e e) (hc : rc_count Q e o c) (nc : ¬ SameRow Q c o)
    (bound : BBLocal Q e o c F) (path : BORepeat Q e o F j G) :
    ∃ b, rc_count Q e o b ∧ ¬ SameRow Q b o ∧ BBLocal Q e o b G := by
  refine (path (fun _ H => BOData Q e o H ∧ H e e ∧
    ∃ a, rc_count Q e o a ∧ ¬ SameRow Q a o ∧ BBLocal Q e o a H)
    (fun _ _ => ⟨data,unit,c,hc,nc,bound⟩) ?_).2.2
  rintro _ _ H ⟨src,one,a,ha,na,old⟩ _
  obtain ⟨d,aa⟩ := (an_group w).reversible.toProbeSum.total a a
  have nd : ¬ SameRow Q d o := fun h => na
    (ro_proper w (roc_nonnegative w ha) (roc_nonnegative w ha)
      ((ag_rows w am_refl am_refl h).mp aa)).1
  exact ⟨bo_repeat_data w src,bo_initial w (cd_self w (count_one w)) one,
    d,count_add w ha ha aa,nd,bb_bound_pass w src one ha na aa old⟩

#print axioms BBLocal
#print axioms bb_bound_pass
#print axioms bb_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
