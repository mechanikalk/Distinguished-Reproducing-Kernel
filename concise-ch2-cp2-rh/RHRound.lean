import RHWhole

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

/-- A count x splits into a multiple of d and a remainder r. The
    complementary count b satisfies r + b = d and is nonzero. -/
theorem count_remainder (w : rw_marked Q e o f M D P) (hx : rc_count Q e o x)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) :
    ∃ q p r b, rc_count Q e o q ∧ am_mul Q e o d q p ∧ IntrinsicSum Q p r x ∧
      rc_count Q e o r ∧ rc_count Q e o b ∧ IntrinsicSum Q r b d ∧ ¬ SameRow Q b o := by
  have g := an_group w
  have plus := g.reversible.toProbeSum.total
  have zero := g.reversible.toProbeSum.zero (ra_origin w)
  have rd := am_star_axis w (rc_self w hd)
  obtain ⟨t,ht,te⟩ := (rc_cases hd).resolve_left nd
  -- Maintain the remainder and the distance to the predecessor of d.
  let R (y : X) := ∃ q p r b, rc_count Q e o q ∧ am_mul Q e o d q p ∧
    IntrinsicSum Q p r y ∧ rc_count Q e o r ∧ rc_count Q e o b ∧ IntrinsicSum Q r b t
  have start : ∀ a, SameRow Q a o → R a := fun a ao =>
    ⟨o,o,o,t,rc_null am_refl,am_zero_right w rd,(rc_add_zero w am_refl).mpr (am_rev ao),
      rc_null am_refl,ht,(zero t).1⟩
  have step : ∀ a y, rc_count Q e o a → R a → IntrinsicSum Q a e y → R y := by
    rintro a y _ ⟨q,p,r,b,hq,dq,pr,hr,hb,rb⟩ ay
    rcases rc_cases hb with bo|⟨v,hv,ve⟩
    · have rt := (rc_add_zero w bo).mp rb
      have re := (ag_rows w rt am_refl am_refl).mpr te
      have pd := (rc_add_step w re pr).mpr ay
      obtain ⟨l,ql⟩ := plus q e
      obtain ⟨u,du,_⟩ := am_total w rd l
      have uy := g.single (ag_distrib w ql dq (am_one_right w rd) du) pd
      exact ⟨l,u,o,t,rc_succ hq ql,du,(rc_add_zero w am_refl).mpr uy,
        rc_null am_refl,ht,(zero t).1⟩
    obtain ⟨s,rs⟩ := plus r e
    exact ⟨q,p,s,v,hq,dq,(rc_add_step w rs pr).mpr ay,rc_succ hr rs,hv,
      an_swap w (az_rotate w ve (an_swap w rs) (an_swap w rb))⟩
  obtain ⟨q,p,r,b,hq,dq,pr,hr,hb,rb⟩ := rc_induct hx R start step
  obtain ⟨u,bu⟩ := plus b e
  exact ⟨q,p,r,u,hq,dq,pr,hr,rc_succ hb bu,(rc_add_step w bu rb).mpr te,roc_live w hb bu⟩

/-- Choose the nearer endpoint of the interval between successive multiples.
    The magnitude a of the signed remainder is at most its complement b. -/
theorem count_round (w : rw_marked Q e o f M D P) (hx : rc_count Q e o x)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) :
    ∃ q p r a b c, Whole Q e o q ∧ am_mul Q e o d q p ∧ IntrinsicSum Q p r x ∧
      Whole Q e o r ∧ rc_count Q e o a ∧ rc_count Q e o b ∧ rc_count Q e o c ∧
      IntrinsicSum Q a b d ∧ IntrinsicSum Q a c b ∧ (SameRow Q r a ∨ IntrinsicSum Q a r o) := by
  obtain ⟨q,p,r,b,hq,dq,pr,hr,hb,rb,_⟩ := count_remainder w hx hd nd
  rcases rc_distance w hr hb with ⟨c,hc,rc|bc⟩
  · exact ⟨q,p,r,r,b,c,.inl hq,dq,pr,.inl hr,hr,hb,hc,rb,rc,.inl am_refl⟩
  have g := an_group w
  have rd := ad_axis w dq
  obtain ⟨l,ql⟩ := g.reversible.toProbeSum.total q e
  obtain ⟨u,du,_⟩ := am_total w rd l
  obtain ⟨v,bv,_⟩ := g.inverse b
  have pd := ag_distrib w ql dq (am_one_right w rd) du
  have dv := ro_back w rb bv
  have vu := az_rotate w (an_swap w dv) (an_swap w pd) (an_swap w pr)
  exact ⟨l,u,v,b,r,c,.inl (rc_succ hq ql),du,an_swap w vu,.inr ⟨b,hb,bv⟩,
    hb,hr,hc,an_swap w rb,bc,.inr bv⟩

/-- Nearest division for signed counts. Negating both quotient and remainder
    retains the same bound, with no choice of an external integer type. -/
theorem whole_round (w : rw_marked Q e o f M D P) (hx : Whole Q e o x)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) :
    ∃ q p r a b c, Whole Q e o q ∧ am_mul Q e o d q p ∧ IntrinsicSum Q p r x ∧
      Whole Q e o r ∧ rc_count Q e o a ∧ rc_count Q e o b ∧ rc_count Q e o c ∧
      IntrinsicSum Q a b d ∧ IntrinsicSum Q a c b ∧ (SameRow Q r a ∨ IntrinsicSum Q a r o) := by
  rcases hx with h|⟨n,hn,nx⟩
  · exact count_round w h hd nd
  obtain ⟨q,p,r,a,b,c,hq,dq,pr,hr,ha,hb,hc,ab,ac,sign⟩ := count_round w hn hd nd
  have g := an_group w
  have rd := ad_axis w dq
  obtain ⟨l,ql,_⟩ := g.inverse q
  obtain ⟨u,du,_⟩ := am_total w rd l
  obtain ⟨v,rv,_⟩ := g.inverse r
  have pu := ag_distrib w ql dq du (am_zero_right w rd)
  obtain ⟨y,uv⟩ := g.reversible.toProbeSum.total u v
  have yx := an_unique w (raq_neg_add w pu rv pr uv) nx
  refine ⟨l,u,v,a,b,c,whole_neg w hq ql,du,(ag_rows w am_refl am_refl yx).mp uv,
    whole_neg w hr rv,ha,hb,hc,ab,ac,?_⟩
  rcases sign with ra|ar
  · exact .inr ((ag_rows w ra am_refl am_refl).mp rv)
  exact .inl (an_unique w rv (an_swap w ar))

#print axioms count_remainder
#print axioms count_round
#print axioms whole_round
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
