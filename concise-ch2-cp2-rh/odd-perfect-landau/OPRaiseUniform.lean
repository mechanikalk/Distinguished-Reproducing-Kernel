import OPRaiseFar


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


/-- For every fixed positive H and all sufficiently large odd
    perfect n, each prime divisor p satisfies 13H p³ < 2H n + p³.
    Choose the threshold before n. No upper bound on n in terms
    of the chosen prime is required. -/
theorem op_raise_uniform {H : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hH : rc_count Q e o H) (nH : ¬ SameRow Q H o) :
    ∃ N y g z, rc_count Q e o N ∧ am_mul Q e o t t y ∧
      IntrinsicSum Q y d g ∧ IntrinsicSum Q g d z ∧
      ∀ n c s p a b i j x u v, DivisorRead Q e o n c s →
        (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s → Smaller Q e o N n →
        CountPrime Q e o p → CountDvd Q e o p n → am_mul Q e o p p a →
        am_mul Q e o p a b → am_mul Q e o z b i → am_mul Q e o H i j →
        IntrinsicSum Q n n x → am_mul Q e o H x u → IntrinsicSum Q u b v →
        Smaller Q e o j v := by
  have plus := (an_group w).reversible.toProbeSum.total
  have hd := rc_succ (count_one w) two
  have ht' := rc_succ hd three
  obtain ⟨y,hy,tt⟩ := cd_mul w ht' ht'
  obtain ⟨g,yg⟩ := plus y d
  obtain ⟨z,gz⟩ := plus g d
  have hz := count_add w (count_add w hy hd yg) hd gz
  obtain ⟨N,hN,far⟩ := op_raise_far w two three four hz hH nH hz tt yg gz
  refine ⟨N,y,g,z,hN,tt,yg,gz,?_⟩
  intro n c s p a b i j x u v read odd perfect big hp pn pp pa zi hj nn hx ub
  have hn := (count_read_counts w read.2).1
  have hb := count_mul w hp.1 (count_mul w hp.1 hp.1 pp) pa
  have nb := aq_live w pa hp.2.1 (aq_live w pp hp.2.1 hp.2.1)
  have hv := count_add w (count_mul w hH (count_add w hn hn nn) hx) hb ub
  have hj' := count_mul w hH (count_mul w hz hb zi) hj
  have zb := aq_comm w zi (cd_axis w hb)
  rcases op_bound w hn (count_mul w hz hb zi) with nx|bn
  · obtain ⟨U,_,I,J,k,V,_,_,_,_,_,_,_,_,_,_,hU,_,zu,_,_,ni,uj,_,_,ik,hk,vb,_⟩ :=
      far n c s p a b i read odd perfect big hp pn pp pa zi nx
    have iJ := op_within_mul w hb zu zb (aq_comm w uj (cd_axis w hb))
    obtain ⟨T,hT,ht⟩ := cd_mul w hH (count_mul w hU hb uj)
    have ui := am_move w hx am_refl ((an_group w).single nn ni) am_refl
    have sum := ag_distrib w ik ui hk ht
    have tv := (op_bound w hv hT).resolve_left fun vt =>
      read_no_back w vb ((op_shift w ub sum).mp vt)
    exact op_limit_strict w hj' hv (op_within_mul w hH iJ hj ht) tv
  obtain ⟨m,hm,_,bm⟩ := bn
  have ix := within_trans w (show Within Q e o i n from ⟨m,hm,bm⟩)
    (show Within Q e o n x from ⟨n,hn,nn⟩)
  exact op_limit_strict w hj' hv (op_within_mul w hH ix hj hx) ⟨b,hb,nb,ub⟩

#print axioms op_raise_uniform
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
