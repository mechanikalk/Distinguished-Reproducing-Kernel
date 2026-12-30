import OPNestLocal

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

/-- A single short block with H marks in every sufficiently long scan.
    Each cofactor occurs H times in the scan. After fixing this block,
    fewer than half as many nonunit divisor rows miss some cofactor. -/
theorem op_nest_block {H : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hb : rc_count Q e o b) (hH : rc_count Q e o H) (nH : ¬ SameRow Q H o) :
    ∃ m F r Z, rc_count Q e o m ∧ (¬ SameRow Q m o) ∧ rc_count Q e o F ∧ Smaller Q e o b F ∧
      CountDvd Q e o d F ∧ am_mul Q e o F m r ∧ rc_count Q e o Z ∧ (¬ SameRow Q Z o) ∧
      (∀ i, rc_count Q e o i → (¬ SameRow Q i o) → Within Q e o i m → CountDvd Q e o i F) ∧
    ∀ L, rc_count Q e o L → Within Q e o Z L →
    ∃ k u v, am_mul Q e o m L k ∧ am_mul Q e o F k u ∧ am_mul Q e o r u v ∧
    ∃ a S V, OPResidueBand Q e o L a ∧ OPRowProduct Q e o S H V ∧
      (∀ p, S p → OPManyBlock Q e o F k v m p a ∧
        ∃ q R W, OPResidueBand Q e o L q ∧ OPNestHit Q e o F k v p q ∧
          OPRowProduct Q e o R H W ∧ ∀ p', R p' → OPNestHit Q e o F k v p' q) ∧
      (∀ p, S p → ∃ q, OPNestEcho Q e o d b H p q) ∧
      ∀ j g, IntrinsicSum Q j j g → Smaller Q e o g H → OPNestAvoid Q e o d b S j := by
  have one := count_one w
  have hd := rc_succ one two
  have nd := roc_live w one two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  obtain ⟨s,hs,six⟩ := cd_mul w ht hd
  obtain ⟨u',hu',eighteen⟩ := cd_mul w hs ht
  obtain ⟨i,hi,eight⟩ := cd_mul w hl hd
  obtain ⟨j,hj,scale⟩ := cd_mul w hi hu'
  have nj := aq_live w scale (aq_live w eight (roc_live w ht four) nd)
    (aq_live w eighteen (aq_live w six (roc_live w hd three) nd) (roc_live w hd three))
  obtain ⟨J,hJ,double⟩ := cd_mul w hj hd
  obtain ⟨m,hm,jm⟩ := cd_mul w hJ hH
  have nm := aq_live w jm (aq_live w double nj nd) nH
  obtain ⟨a,ba⟩ := (an_group w).reversible.toProbeSum.total b e
  have ha := rc_succ hb ba
  have na := roc_live w hb ba
  obtain ⟨A,am⟩ := (an_group w).reversible.toProbeSum.total a m
  have hA := count_add w ha hm am
  have nA : ¬ SameRow Q A o := fun Ao => na (ro_proper w (roc_nonnegative w ha)
    (roc_nonnegative w hm) ((ag_rows w am_refl am_refl Ao).mp am)).1
  obtain ⟨z,hz,la⟩ := cd_mul w hl hA
  obtain ⟨_,_,dz,_⟩ := rpow_total w (cd_axis w hd) hz
  obtain ⟨g,hg,ng,_,cover⟩ := op_short_cover w two three four hA nA la dz
  obtain ⟨F,hF,dg⟩ := cd_mul w hd hg
  have gf : CountDvd Q e o g F := ⟨d,hd,aq_comm w dg (cd_axis w hg)⟩
  have stride : ∀ i, rc_count Q e o i → (¬ SameRow Q i o) → Within Q e o i m → CountDvd Q e o i F :=
    fun i hi ni im => cd_trans w (cover i hi ni (within_trans w im ⟨a,ha,an_swap w am⟩)) gf
  have af := cd_trans w (cover a ha na ⟨m,hm,am⟩) gf
  have bf := (op_bound w hF hb).resolve_left fun fb => read_no_back w
    ⟨e,one,am_one_live w,ba⟩ (within_trans w (divisor_within w ha (aq_live w dg nd ng) af) fb)
  obtain ⟨r,Z,fr,hZ,nZ,scan⟩ :=
    op_nest_fan w two three four six eighteen eight scale double jm hg ng dg hH nH
  have df : CountDvd Q e o d F := ⟨g,hg,dg⟩
  have nf := aq_live w dg nd ng
  refine ⟨m,F,r,Z,hm,nm,hF,bf,df,fr,hZ,nZ,stride,?_⟩
  intro L hL low
  obtain ⟨h,hh,HL⟩ := cd_mul w hH hL
  obtain ⟨k,hk,Jh⟩ := cd_mul w hJ hh
  obtain ⟨u,hu,fk⟩ := cd_mul w hF hk
  obtain ⟨v,_,ru⟩ := cd_mul w (count_mul w hF hm fr) hu
  obtain ⟨a',S,V,band,prod,all⟩ := scan L h k u v hL low HL Jh fk ru
  have nL : ¬ SameRow Q L o := by
    intro Lo
    obtain ⟨y,hy,zy⟩ := low
    exact nZ (ro_proper w (roc_nonnegative w hZ) (roc_nonnegative w hy)
      ((ag_rows w am_refl am_refl Lo).mp zy)).1
  have nv := aq_live w ru (aq_live w fr nf nm)
    (aq_live w fk nf (aq_live w (am_compose w jm HL Jh) nm nL))
  have uv := divisor_within w hu nv (show CountDvd Q e o u v from
    ⟨r,count_mul w hF hm fr,aq_comm w ru (cd_axis w hu)⟩)
  have read : ∀ p, S p → ∃ q, OPNestEcho Q e o d b H p q ∧ OPNestHit Q e o F k v p q := by
    intro p sp
    obtain ⟨q,R,W,bq,hit,rows,each⟩ := (all p sp).2
    exact ⟨q,⟨op_nest_read w hb hF nf df bf fk uv bq.1 hit,R,W,rows,
      fun s rs => op_nest_read w hb hF nf df bf fk uv bq.1 (each s rs)⟩,hit⟩
  obtain ⟨p,sp⟩ := op_crowd_row prod nH
  obtain ⟨_,_,y,z,_,_,ym,ml,_⟩ := (all p sp).1
  refine ⟨k,u,v,am_compose w jm HL Jh,fk,ru,a',S,V,band,prod,all,?_,
    op_nest_local w two hF nf df fk uv stride ym ml prod (fun s ss => (all s ss).1) read⟩
  intro s ss
  obtain ⟨q,rd,_⟩ := read s ss
  exact ⟨q,rd⟩

#print axioms op_nest_block
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
