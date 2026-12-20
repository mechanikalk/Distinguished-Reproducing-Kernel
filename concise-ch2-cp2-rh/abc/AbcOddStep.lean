import AbcFaceOutside

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f b c d h x : X}

/-- For b = 4q and c = 1 + b, the new factor c + 1 is twice t = 2q + 1.
    The identity b(q + 1) + 1 = t² certifies coprimality. -/
theorem abc_odd_step (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (dd : am_mul Q e o d d h)
    (hb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (eb : IntrinsicSum Q e b c) (even : CountDvd Q e o h b)
    (cc : am_mul Q e o c c x) :
    ∃ l t y, IntrinsicSum Q c e l ∧ am_mul Q e o d t l ∧
      rc_count Q e o t ∧ (¬ SameRow Q t o) ∧ (¬ SameRow Q t e) ∧
      CountCoprime Q e o b t ∧ am_mul Q e o b l y ∧ IntrinsicSum Q e y x ∧
      CountDvd Q e o h y := by
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  have hd := rc_succ (count_one w) two
  have hc := count_add w (count_one w) hb eb
  obtain ⟨l,ce⟩ := plus c e
  have hl := rc_succ hc ce
  obtain ⟨y,_,bl⟩ := cd_mul w hb hl
  have ey := abc_square_difference w (count_one w) hc eb (an_swap w ce) am_one_left cc bl
  have hy := cd_trans w even ⟨l,hl,bl⟩
  obtain ⟨q,hq,hq'⟩ := even
  obtain ⟨m,hm,dq⟩ := cd_mul w hd hq
  obtain ⟨v,_,dv⟩ := cd_mul w hd hm
  have dm := am_move w dv am_refl am_refl (am_rev (am_assoc w dd dq hq' dv))
  obtain ⟨t,me⟩ := plus m e
  have ht := rc_succ hm me
  have bd := az_rotate w (an_swap w eb) two ce
  have dt := (ri_double w two).mpr (raq_medial w ((ri_double w two).mp dm) two me me bd)
  have ne : ¬ SameRow Q t e := by
    intro te
    have mo := rc_injective w me (law.reversible.toProbeSum.zero (ra_origin w) e).1 te
    exact nb ((am_zero w dm).mpr (.inr mo))
  refine ⟨l,t,y,ce,dt,ht,roc_live w hm me,ne,?_,bl,ey,hy⟩
  obtain ⟨u,qe⟩ := plus q e
  obtain ⟨s,te⟩ := plus t e
  have md := az_rotate w me two te
  have du := (ri_double w two).mpr (raq_medial w ((ri_double w two).mp dq) two qe qe md)
  obtain ⟨i,_,ms⟩ := cd_mul w hm (rc_succ ht te)
  obtain ⟨j,_,tt⟩ := cd_mul w ht ht
  have bu := am_compose w (aq_comm w dm (cd_axis w hm)) du ms
  have ij := abc_square_difference w (count_one w) ht (an_swap w me) (an_swap w te)
    am_one_left tt ms
  exact (count_coprime_bezout w hb ht).mpr ⟨u,t,i,j,rc_succ hq qe,ht,bu,tt,.inl (an_swap w ij)⟩

#print axioms abc_odd_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
