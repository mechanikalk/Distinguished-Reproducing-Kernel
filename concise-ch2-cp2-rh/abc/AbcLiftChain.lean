import AbcLiftParity
import AbcRaisedData

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d h j l m n p r s t u x y z H K L : X}

/-- The final output row of a composite degree also serves as the output
    for the last factor, starting from the intermediate power. -/
theorem abc_lift_factor_power (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (jp : am_mul Q e o j p d)
    (aj : rpow_at Q e o a j u) (ad : rpow_at Q e o a d x) :
    rpow_at Q e o u p x := by
  obtain ⟨v,_,up,_⟩ := rpow_total w (rpow_axis w aj) hp
  exact rpow_move w up am_refl am_refl (rpow_unique w (abc_power_iterate w aj up jp) ad)

/-- Each occurrence of an odd prime in the degree contributes its double.
    The intermediate sum stays above three since it contains the old sum
    as a divisor. The prime step is supplied separately. -/
theorem abc_lift_chain (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e h) (three : IntrinsicSum Q h e l)
    (step : ∀ a b c n r d x y z m s L H, AbcPoint Q e o a b c n r →
      Smaller Q e o l c → CountPrime Q e o d → (¬ CountDvd Q e o h d) →
      rpow_at Q e o a d x → rpow_at Q e o b d y → AbcPoint Q e o x y z m s →
      IntrinsicSum Q d d L → am_mul Q e o L r H → Within Q e o H s)
    (point : AbcPoint Q e o a b c n r) (big : Smaller Q e o l c)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (odd : ¬ CountDvd Q e o h d)
    (ad : rpow_at Q e o a d x) (bd : rpow_at Q e o b d y)
    (out : AbcPoint Q e o x y z m s) (len : CountLength Q e o d t)
    (ht : rpow_at Q e o h t K) (Kd : am_mul Q e o K d L) (Lr : am_mul Q e o L r H) :
    Within Q e o H s := by
  have hh := rc_succ (count_one w) two
  have hl := rc_succ hh three
  obtain ⟨_,_,_,_,hr,_⟩ := abc_positive w point
  let S := fun j => (¬ CountDvd Q e o h j) → ∀ A B C N R i U V W,
    rpow_at Q e o a j A → rpow_at Q e o b j B → AbcPoint Q e o A B C N R →
    CountLength Q e o j i → rpow_at Q e o h i U → am_mul Q e o U j V →
    am_mul Q e o V r W → Within Q e o W R
  refine count_prime_induction w hd nd S ?_ ?_ odd x y z m s t K L H ad bd out len ht Kd Lr
  · intro j je _ A B C N R i U V W aj bj next ji hi Uj Vr
    have aA := rpow_congr w (rpow_one w (cd_axis w point.1)) aj am_refl (am_rev je)
    have bB := rpow_congr w (rpow_one w (cd_axis w point.2.1)) bj am_refl (am_rev je)
    have rR := (abc_point_unique w point next aA bB).2.2
    have Ue := (rpow_zero_iff w (cd_axis w hh) (tally_unit w ji je)).mp hi
    have Ve := am_congr w Uj am_one_left Ue je
    have Wr := am_congr w Vr am_one_left Ve am_refl
    exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_trans Wr rR)⟩
  intro p j d' hp hj _ ih pj odd' x' y' z' m' s' t' K' L' H' ax by' final dt ht' Kd' Lr'
  have jp := aq_comm w pj (cd_axis w hj)
  have oj : ¬ CountDvd Q e o h j := fun div => odd' (cd_trans w div ⟨p,hp.1,jp⟩)
  have op : ¬ CountDvd Q e o h p := fun div => odd' (cd_trans w div ⟨j,hj,pj⟩)
  obtain ⟨u,v,hu,uv,vj⟩ := (abc_lift_parity w two hj).mp oj
  obtain ⟨A,B,C,N,R,_,_,_,_,_,_,_,_,data⟩ := abc_raised_data w point hu uv vj
  obtain ⟨aj,bj,mid,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cC,_⟩ := data
  obtain ⟨hC,_,_,_,hR,_⟩ := abc_positive w mid
  have lC := (abc_order w hC hl).resolve_left fun Cl => read_no_back w big (within_trans w cC Cl)
  obtain ⟨i,g,ji,ge,ig⟩ := tally_strip w (length_weight w) dt hp hj pj
  obtain ⟨U,_,hi,_⟩ := rpow_total w (cd_axis w hh) (tally_output w (length_weight w) ji)
  have hU := (rpow_step w hi ((ag_rows w am_refl ge am_refl).mp ig)).mp ht'
  obtain ⟨V,hV,Uj⟩ := cd_mul w (abc_power_count w hh hi) hj
  obtain ⟨W,hW,Vr⟩ := cd_mul w hV hr
  have WR := ih oj A B C N R i U V W aj bj mid ji hi Uj Vr
  obtain ⟨T,hT,hp'⟩ := cd_mul w hh hp.1
  obtain ⟨F,_,TR⟩ := cd_mul w hT hR
  have Fs := step A B C N R p x' y' z' m' s' T F mid lC hp op
    (abc_lift_factor_power w hp.1 jp aj ax) (abc_lift_factor_power w hp.1 jp bj by')
    final ((ri_double w two).mp hp') TR
  have TV := aq_quad w hU pj hp' Uj Kd'
  obtain ⟨G,_,TW⟩ := cd_mul w hT hW
  have TH := am_move w TW am_refl am_refl (am_rev (am_assoc w TV Vr Lr' TW))
  exact within_trans w (abc_mul_mono w hT hR (abc_within_self w T) WR TH TR) Fs

#print axioms abc_lift_factor_power
#print axioms abc_lift_chain
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
