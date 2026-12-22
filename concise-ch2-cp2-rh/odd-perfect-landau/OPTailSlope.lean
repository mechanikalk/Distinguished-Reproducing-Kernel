import OPTailSmall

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

/-- The cutoff rises by one after removing the least prime.
    The factor t/(t+1) from the power then cancels the next
    cutoff. The final coefficient t+k never changes. -/
theorem op_tail_slope (w : rw_marked Q e o f M D P)
    (read : DivisorRead Q e o n c s) (few : OPFew Q e o n k) (ht : rc_count Q e o t)
    (high : ∀ p, CountPrime Q e o p → CountDvd Q e o p n → Smaller Q e o t p)
    (tk : IntrinsicSum Q t k l) (ts : am_mul Q e o t s r) (ln : am_mul Q e o l n x) :
    Within Q e o r x ∧ ((¬ SameRow Q n e) → Smaller Q e o r x) := by
  refine row_count_descent w (fun n => ∀ c s k t l r x,
    DivisorRead Q e o n c s → OPFew Q e o n k → rc_count Q e o t →
    (∀ p, CountPrime Q e o p → CountDvd Q e o p n → Smaller Q e o t p) →
    IntrinsicSum Q t k l → am_mul Q e o t s r → am_mul Q e o l n x →
    Within Q e o r x ∧ ((¬ SameRow Q n e) → Smaller Q e o r x))
    ?_ (count_read_counts w read.2).1 c s k t l r x read few ht high tk ts ln
  intro n hn ih c s k t l r x read few ht high tk ts ln
  rcases hs_row_cases w n e with ne|ne
  · have se := (divisor_read_unique w read (readings_unit w).1 ne).2
    have tn := am_move w ts am_refl (am_trans se (am_rev ne)) am_refl
    exact ⟨op_within_mul w hn ⟨k,few.1,tk⟩ (aq_comm w tn (cd_axis w hn))
      (aq_comm w ln (cd_axis w hn)),fun miss => (miss ne).elim⟩
  obtain ⟨p,hp,pn,least⟩ := op_contact_least w hn read.1 ne
  obtain ⟨i,a,m,h,b,j,u,_,pow,am,free,power,base,_,bu⟩ := op_split_read w hp read
  obtain ⟨ha,_,hb⟩ := count_read_counts w power.2
  obtain ⟨hm,_,hu⟩ := count_read_counts w base.2
  have ma := aq_comm w am (cd_axis w hm)
  have mn : CountDvd Q e o m n := ⟨a,ha,ma⟩
  have nae : ¬ SameRow Q a e := fun ae =>
    free (cd_move w pn am_refl (am_congr w am am_one_left ae am_refl))
  obtain ⟨d,dk,rest⟩ := op_tail_remove w few hp pn mn free
  obtain ⟨H,te⟩ := (an_group w).reversible.toProbeSum.total t e
  have hH := rc_succ ht te
  have hP := op_many_succ w (high p hp pn) te
  have higher : ∀ q, CountPrime Q e o q → CountDvd Q e o q m → Smaller Q e o H q := by
    intro q hq qm
    obtain ⟨g,hg,pg⟩ := least q hq (cd_trans w qm mn)
    have ng : ¬ SameRow Q g o := fun go => free
      (cd_move w qm (am_rev ((rc_add_zero w go).mp pg)) am_refl)
    exact op_limit_strict w hH hq.1 hP ⟨g,hg,ng,pg⟩
  obtain ⟨y,td⟩ := (an_group w).reversible.toProbeSum.total t d
  have hl := count_add w ht few.1 tk
  have Hd := an_swap w (az_rotate w (an_swap w td) te ((rc_add_step w dk td).mp tk))
  obtain ⟨P',hP',Hu⟩ := cd_mul w hH hu
  obtain ⟨Q',_,lm⟩ := cd_mul w hl hm
  have pq := (ih m hm (cd_drop w hm ha read.1 ma nae) j u d H l P' Q' base rest hH higher Hd Hu lm).1
  obtain ⟨v,_,tb⟩ := cd_mul w ht hb
  obtain ⟨z,_,Ha⟩ := cd_mul w hH ha
  obtain ⟨F,_,ap⟩ := cd_mul w ha hP'
  have vu := am_compose w tb bu ts
  have zu := am_compose w (aq_comm w Ha (cd_axis w ha)) Hu ap
  have rf := op_growth_three_scale w hu (divisor_prefix_live w hm base.2 base.1).2
    (op_scan_ceiling w hp pow power ht te hP tb Ha)
    (aq_comm w vu (cd_axis w hu)) (aq_comm w zu (cd_axis w hu))
  have fx := op_within_mul w ha pq ap (aq_comm w (am_compose w lm ma ln) (cd_axis w ha))
  have rx := (op_bound w (count_mul w hl hn ln)
    (count_mul w ht (count_read_counts w read.2).2.2 ts)).resolve_left
    (fun xr => read_no_back w rf (within_trans w fx xr))
  obtain ⟨g,hg,_,rg⟩ := id rx
  exact ⟨⟨g,hg,rg⟩,fun _ => rx⟩

#print axioms op_tail_slope
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
