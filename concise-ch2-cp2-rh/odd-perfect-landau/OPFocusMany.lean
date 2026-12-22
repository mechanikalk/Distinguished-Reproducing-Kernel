import OPFocusStrip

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


/-- Choose the threshold before n, p or a factorization has
    been seen. Each prime whose cube is within factor K of
    an odd perfect n must occur once and give the same
    concentration of divisor readings on at least h+1 rows. -/
theorem op_focus_many {K : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hK : rc_count Q e o K) (hh : rc_count Q e o h) :
    ∃ L W J H, rc_count Q e o L ∧ am_mul Q e o K d W ∧ am_mul Q e o W d J ∧
      IntrinsicSum Q h e H ∧ ∀ n c s p a y x, DivisorRead Q e o n c s →
        (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s → Smaller Q e o L n →
        CountPrime Q e o p → CountDvd Q e o p n → am_mul Q e o p p a →
        am_mul Q e o p a y → am_mul Q e o K y x → Within Q e o n x →
        ∃ m q v b i z, rc_count Q e o m ∧ am_mul Q e o p m n ∧ (¬ CountDvd Q e o p m) ∧
          IntrinsicSum Q p e q ∧ DivisorRead Q e o m b i ∧ am_mul Q e o p v i ∧
          IntrinsicSum Q m m z ∧ am_mul Q e o q v z ∧ OPFocus Q e o d p m q v W J H := by
  have plus := (an_group w).reversible.toProbeSum.total
  have hd := rc_succ (count_one w) two
  obtain ⟨W,hW,kd⟩ := cd_mul w hK hd
  obtain ⟨J,hJ,wd⟩ := cd_mul w hW hd
  obtain ⟨H,he⟩ := plus h e
  obtain ⟨g,hj⟩ := plus h J
  obtain ⟨u,ge⟩ := plus g e
  obtain ⟨f',ue⟩ := plus u e
  have hu := rc_succ (count_add w hh hJ hj) ge
  obtain ⟨A,hA,once⟩ := op_focus_base w two hK
  obtain ⟨B,hB,_,cap⟩ := op_isolate_few w two three four (rc_succ hu ue)
  obtain ⟨L,ab⟩ := plus A B
  refine ⟨L,W,J,H,count_add w hA hB ab,kd,wd,he,?_⟩
  rintro n c s p a y x read odd perfect high hp ⟨m,hm,pm⟩ pp pa ky nx
  have hn := (count_read_counts w read.2).1
  have free := once n c s p m a y x read odd perfect (op_limit_strict w hA hn ⟨B,hB,ab⟩ high)
    hp hm pm pp pa ky nx
  obtain ⟨_,q,b,i,v,z,U,_,pe,base,hv,ov,pv,mm,qv,wp,low⟩ :=
    op_scale_single w two hK kd read odd perfect hp hm pm free pp pa ky nx
  have pn : CountDvd Q e o p n := ⟨m,hm,pm⟩
  have om := fun dm => odd (cd_trans w dm ⟨p,hp.1,aq_comm w pm (cd_axis w hm)⟩)
  refine ⟨m,q,v,b,i,z,hm,pm,free,pe,base,pv,mm,qv,op_focus_strip w two hW wd wp low hp
    (fun dp => odd (cd_trans w dp pn)) hv ov pv pe qv mm base om hh he hj ge ?_⟩
  intro few
  have prev := op_tail_restore w hp pn (rpow_one w (cd_axis w hp.1)) hm pm free base few hu ue
  exact read_no_back w high (within_trans w (cap n c s read odd perfect prev) ⟨A,hA,an_swap w ab⟩)

#print axioms op_focus_many
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
