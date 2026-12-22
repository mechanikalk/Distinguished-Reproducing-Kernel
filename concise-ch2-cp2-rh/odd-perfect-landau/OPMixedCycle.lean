import OPMixedFive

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

/-- A threefold common factor cannot remain when the first
    full power reads a prime. The two scans are tested at the
    same half X of p+1 and the same multiple 3X. -/
theorem op_mixed_cycle (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hr : CountPrime Q e o r) (rd : ¬ CountDvd Q e o r d)
    (pow : rpow_at Q e o r k a) (first : DivisorRead Q e o a h b)
    (hp : CountPrime Q e o p) (bp : SameRow Q b p)
    (hx : rc_count Q e o x) (xx : IntrinsicSum Q x x n) (pe : IntrinsicSum Q p e n)
    (tx : am_mul Q e o t x m) (base : DivisorRead Q e o m j u)
    (ta : am_mul Q e o t a u) (odd : ¬ CountDvd Q e o d m) (rt : ¬ SameRow Q r t) : False := by
  have hd := rc_succ (count_one w) two
  have ht := count_prime_three w two three
  have dr : ¬ CountDvd Q e o d r := by
    rintro ⟨i,hi,di⟩
    have de : ¬ SameRow Q d e := fun eq => am_one_live w
      (rc_injective w two ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 eq)
    have ie := (hr.2.2.2 d i hd hi di).resolve_left de
    exact rd (cd_move w (cd_self w hr.1) am_refl
      (am_congr w di (am_one_right w (cd_axis w hd)) am_refl ie))
  obtain ⟨q,y,v,_,_,z,i,c,l,s,o',j',hq,oq,_,qq,yv,_,tv,read,sa,_,_,_,scan,ri,tc,rz,
    miss,qy,qe,_⟩ := op_mixed_split w two three hr dr rt pow ta base odd ⟨x,hx,tx⟩
  obtain ⟨P,hP,rr⟩ := cd_mul w hr.1 hr.1
  have xe := (op_cycle_once w two hr rd pow first hp bp hx pe xx rr).1
  have hy := count_mul w hq.1 hq.1 qq
  have hv := (count_read_counts w read.2).1
  have vm : CountDvd Q e o v m := ⟨y,hy,aq_comm w yv (cd_axis w hv)⟩
  have ov : ¬ CountDvd Q e o d v := fun dv => odd (cd_trans w dv vm)
  obtain ⟨v',_,tq⟩ := cd_mul w ht.1 hq.1
  have vv := op_mixed_row w hr ht.1 hq.1 hy hv tx xe yv qy qe tq
  have full := rpow_succ (rpow_one w (cd_axis w hq.1)) two qq
  have qt := rpow_succ full three qy
  obtain ⟨z',a',i',b',m',hz,oz,zz,power,br,hm,am',fm,off⟩ :=
    op_mixed_block w two three hr rd pow rr read sa hq qt qe tq vv tv miss ov qq scan rz
      (fun _ => op_mixed_rule w two three hr pow first bp hx xx pe tx vm)
  have pz := op_mixed_high w two three hr rt rr hz zz power br hq oq qq scan ri tc rz
  have fq := op_mixed_free_base w hr rr hq full scan pz three
    (op_distinct_free w ht hr (fun tr => rt (am_rev tr)))
  have nP := aq_live w rr hr.2.1 hr.2.1
  have fy := op_period_pair w hr hP nP qq fq fq
  obtain ⟨l',hl,ym⟩ := cd_mul w hy hm
  have al := op_reassociate w am' (aq_comm w ym (cd_axis w hm))
    (aq_comm w yv (cd_axis w hv))
  have nx : ¬ SameRow Q x o := fun xo => base.1 ((am_zero w tx).mpr (.inr xo))
  obtain ⟨g,s',p',hg,rg,eg,hs,se,rs,gg⟩ :=
    op_cycle_coefficient w two hr rd pow first hp bp hx nx pe xx
  refine op_mixed_finish w two three hr rr hg rg eg hs se rs gg tx hz oz zz power br hl al
    (op_period_pair w hr hP nP ym fy fm) ?_
  intro diff
  have both := off diff
  exact ⟨cd_trans w both.1 ⟨y,hy,aq_comm w ym (cd_axis w hm)⟩,both.2⟩

#print axioms op_mixed_cycle
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
