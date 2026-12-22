import OPGridExtend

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

/-- Starting at the square of c, keep the same side until
    the next count leaves the interval. Doubling the side
    then puts the old upper endpoint at the new lower one. -/
theorem op_grid_window (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hc : rc_count Q e o c) (nc : ¬ SameRow Q c o)
    (cc : am_mul Q e o c c a) (da : am_mul Q e o d a z)
    (hk : rc_count Q e o k) (low : Within Q e o z k) :
    ∃ n b j u, rc_count Q e o n ∧ (¬ SameRow Q n o) ∧ am_mul Q e o n n b ∧
      Within Q e o c b ∧ am_mul Q e o d b j ∧ Within Q e o j k ∧
      am_mul Q e o l j u ∧ Within Q e o k u := by
  have one := count_one w
  have hd := rc_succ one two
  have nd := roc_live w one two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have nl := roc_live w ht four
  have ha := count_mul w hc hc cc
  have na := aq_live w cc nc nc
  have hz := count_mul w hd ha da
  obtain ⟨i,hi,zi⟩ := low
  refine rc_induct hi (fun i => ∀ k, rc_count Q e o k → IntrinsicSum Q z i k →
    ∃ n b j u, rc_count Q e o n ∧ (¬ SameRow Q n o) ∧ am_mul Q e o n n b ∧
      Within Q e o c b ∧ am_mul Q e o d b j ∧ Within Q e o j k ∧
      am_mul Q e o l j u ∧ Within Q e o k u) ?_ ?_ k hk zi
  · intro i io k _ zk
    obtain ⟨u,_,lz⟩ := cd_mul w hl hz
    have kz := am_rev ((rc_add_zero w io).mp zk)
    have nu := aq_live w lz nl (aq_live w da nd na)
    exact ⟨c,a,z,u,hc,nc,cc,divisor_within w hc na ⟨c,hc,cc⟩,da,⟨i,rc_null io,zk⟩,lz,
      within_trans w ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr kz⟩
        (divisor_within w hz nu ⟨l,hl,aq_comm w lz (cd_axis w hz)⟩)⟩
  intro i s hi ih ie k hk zk
  obtain ⟨r,zr⟩ := (an_group w).reversible.toProbeSum.total z i
  have re := bezout_translate w ie zr zk
  obtain ⟨n,b,j,u,hn,nn,sq,cb,db,jr,lj,ru⟩ := ih r (count_add w hz hi zr) zr
  have hb := count_mul w hn hn sq
  have hu := count_mul w hl (count_mul w hd hb db) lj
  rcases op_bound w hk hu with ku|⟨p,hp,_,up⟩
  · exact ⟨n,b,j,u,hn,nn,sq,cb,db,within_trans w jr ⟨e,one,re⟩,lj,ku⟩
  have nu := aq_live w lj nl (aq_live w db nd (aq_live w sq nn nn))
  obtain ⟨g,hg,ge⟩ := (rc_cases hu).resolve_left nu
  obtain ⟨x,hx,dn⟩ := cd_mul w hd hn
  obtain ⟨y,_,lb⟩ := cd_mul w hl hb
  obtain ⟨v,_,lu⟩ := cd_mul w hl hu
  obtain ⟨q,_,ld⟩ := cd_mul w hl hd
  have dy := az_exchange w ld (aq_comm w ld (cd_axis w hd)) db lb lj
  have by' := divisor_within w hb (aq_live w lb nl (aq_live w sq nn nn))
    ⟨l,hl,aq_comm w lb (cd_axis w hb)⟩
  obtain ⟨m,_,du⟩ := cd_mul w hd hu
  have km := op_limit_add w ru ⟨g,hg,an_swap w ge⟩ re ((ri_double w two).mp du)
  have mv := op_within_mul w hu ⟨d,hd,az_rotate w three two four⟩
    (aq_comm w du (cd_axis w hu)) (aq_comm w lu (cd_axis w hu))
  exact ⟨x,y,u,v,hx,aq_live w dn nd nn,aq_quad w (op_four w two three four) sq dn dn lb,
    within_trans w cb by',dy,⟨p,hp,up⟩,lu,within_trans w km mv⟩

#print axioms op_grid_window
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
