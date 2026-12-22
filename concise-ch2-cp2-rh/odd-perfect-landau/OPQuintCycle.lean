import OPQuintSplit

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f f' a b c d g h i j k l m n p q r s t u v x y z : X}

/-- A fivefold cycle cannot close at a prime first reading.
    The same half x of p+1 is used in both comparisons. -/
theorem op_quint_cycle {F : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (hr : CountPrime Q e o r) (rd : ¬ CountDvd Q e o r d)
    (pow : rpow_at Q e o r k a) (first : DivisorRead Q e o a h b)
    (hp : CountPrime Q e o p) (bp : SameRow Q b p)
    (hx : rc_count Q e o x) (xx : IntrinsicSum Q x x n) (pe : IntrinsicSum Q p e n)
    (tx : am_mul Q e o F x m) (base : DivisorRead Q e o m j u)
    (ta : am_mul Q e o F a u) (odd : ¬ CountDvd Q e o d m) (rt : ¬ SameRow Q r F) : False := by
  have hf := op_five_prime w two three four five
  obtain ⟨q,y,v,i,z,h',b',y',c,s,p',hq,low,tv,full,yv,scan,rh,fb,rz,hy',yy,read,sa,qy,qe⟩ :=
    op_quint_split w two three four five hr rd rt pow ta base odd ⟨x,hx,tx⟩
  obtain ⟨P,hP,rr⟩ := cd_mul w hr.1 hr.1
  have once := op_cycle_once w two hr rd pow first hp bp hx pe xx rr
  have hy := op_period_power_count w hq.1 full
  have hv := (count_read_counts w read.2).1
  have vm : CountDvd Q e o v m := ⟨y,hy,aq_comm w yv (cd_axis w hv)⟩
  have ov : ¬ CountDvd Q e o d v := fun dv => odd (cd_trans w dv vm)
  obtain ⟨v',_,tq⟩ := cd_mul w hf.1 hq.1
  have vv := op_mixed_row w hr hf.1 hq.1 hy hv tx once.1 yv qy qe tq
  have qt := rpow_succ full five qy
  have nx : ¬ SameRow Q x o := fun xo => base.1 ((am_zero w tx).mpr (.inr xo))
  obtain ⟨g,s',a',hg,rg,eg,hs,se,rs,gg⟩ :=
    op_cycle_coefficient w two hr rd pow first hp bp hx nx pe xx
  have none := op_quint_exact w two three four five hr rd pow rr read sa hq qt qe tq vv tv ov
    (fun _ => op_quint_rule w two hf hr pow first bp hx xx pe tx vm hy' yy)
    rt low full scan rh fb rz yv tx hg rg eg hs se rs gg
  obtain ⟨fv,ft⟩ := op_quint_period w two hf hr rd pow rr read sa none
  have free := ft tv
  obtain ⟨m',hm,tm⟩ := tv
  have back := op_mixed_free_div w hr hP (aq_live w rr hr.2.1 hr.2.1) hm tm free fv
  obtain ⟨u',_,ym⟩ := cd_mul w hy hm
  have tu := op_reassociate w tm (aq_comm w ym (cd_axis w hm)) (aq_comm w yv (cd_axis w hv))
  have ux := (am_cancel w hf.2.1 tu tx).mpr am_refl
  exact op_quint_free w two three four five hr rt rr hg rg eg hs se rs gg once.1 once.2
    hq low full scan rh fb rz hm (am_move w ym am_refl am_refl ux) back

#print axioms op_quint_cycle
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
