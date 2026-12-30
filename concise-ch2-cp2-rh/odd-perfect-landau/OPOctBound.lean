import OPOctBoundFive

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- The exceptional prime is five or seventeen. In the second
    case the full residual square r has reading a, so the growth
    bound applies to r itself. Yet a ≤ b ≤ 17r ≤ 4pr². -/
theorem op_oct_bound {F N E : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (tt : am_mul Q e o t t N) (de : am_mul Q e o d N E)
    (hp : CountPrime Q e o p) (odd : ¬ CountDvd Q e o d p)
    (pow : rpow_at Q e o p k a) (oa : ¬ CountDvd Q e o d a)
    (first : DivisorRead Q e o a h b) (base : DivisorRead Q e o m j u)
    (om : ¬ CountDvd Q e o d m) (free : ¬ CountDvd Q e o p m)
    (nb : am_mul Q e o N b m) (ea : am_mul Q e o E a u) : False := by
  have one := count_one w
  have ht := rc_succ (rc_succ one two) three
  have hl := rc_succ ht four
  have hF := rc_succ hl five
  have hN := count_mul w ht ht tt
  obtain ⟨L,ke⟩ := (an_group w).reversible.toProbeSum.total k e
  obtain ⟨g,_,gg⟩ := cd_mul w hF hF
  obtain ⟨big,fp,pt⟩ := op_oct_length w two three four five tt de hp odd pow oa first
    base om free nb ea ke gg
  obtain ⟨s,r,y,c,v,hs,sr,_,hy,yy,nr,rest,alt⟩ :=
    op_oct_back w two three four five tt de hp odd pow oa first base om free nb ea
  rcases alt with ⟨sf,ta⟩|⟨se,va⟩
  · have ne := (op_oct_start w two three tt hp odd pow first om free nb ke).1
    exact op_oct_five w two three four five tt hp odd ne pt fp pow first nb om ke gg big
      (am_move w sr sf am_refl am_refl) nr rest ta
  have hr := count_mul w hy hy yy
  have rm : CountDvd Q e o r m := ⟨s,hs.1,aq_comm w sr (cd_axis w hr)⟩
  obtain ⟨ha,_,hb⟩ := count_read_counts w first.2
  obtain ⟨X',hX,cc⟩ := cd_mul w hr hr
  obtain ⟨Y,hY,px⟩ := cd_mul w hp.1 hX
  obtain ⟨Z,_,ly⟩ := cd_mul w hl hY
  have gap := op_oct_growth w two three four five tt hp pt fp pow first nb om ke gg big rm
    rest (cd_move w (cd_self w ha) (am_rev va) am_refl) hy yy cc px ly
  obtain ⟨U,hU,pr⟩ := cd_mul w hp.1 hr
  obtain ⟨V,_,lu⟩ := cd_mul w hl hU
  have vr := am_compose w lu (am_compose w pr cc px) ly
  have ru := divisor_within w hr (aq_live w pr hp.2.1 rest.1)
    ⟨p,hp.1,aq_comm w pr (cd_axis w hr)⟩
  have dl : Within Q e o d l := within_trans w ⟨e,one,three⟩ ⟨e,one,four⟩
  have ev := op_mul_limits w hl hN dl (within_trans w (divisor_within w hN rest.1 nr) ru) de lu
  have cap := op_within_mul w hr (within_trans w ⟨e,one,se⟩ ev)
    (aq_comm w sr (cd_axis w hr)) (aq_comm w vr (cd_axis w hr))
  have bm := divisor_within w hb base.1 ⟨N,hN,aq_comm w nb (cd_axis w hb)⟩
  exact read_no_back w gap (within_trans w (op_sum_bound w first) (within_trans w bm cap))

#print axioms op_oct_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
