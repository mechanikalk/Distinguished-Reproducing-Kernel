import OPCubicFar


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
    perfect n, each prime divisor p satisfies 9H p³ < 2H n + p³.
    Choose the threshold before n. No upper bound on n in terms
    of the chosen prime is required. -/
theorem op_cubic_uniform {H : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hH : rc_count Q e o H) (nH : ¬ SameRow Q H o) :
    ∃ N y z, rc_count Q e o N ∧ IntrinsicSum Q l l y ∧ IntrinsicSum Q y e z ∧
      ∀ n c s p a b i j x u v, DivisorRead Q e o n c s →
        (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s → Smaller Q e o N n →
        CountPrime Q e o p → CountDvd Q e o p n → am_mul Q e o p p a →
        am_mul Q e o p a b → am_mul Q e o z b i → am_mul Q e o H i j →
        IntrinsicSum Q n n x → am_mul Q e o H x u → IntrinsicSum Q u b v →
        Smaller Q e o j v := by
  have plus := (an_group w).reversible.toProbeSum.total
  have hl := rc_succ (rc_succ (rc_succ (count_one w) two) three) four
  obtain ⟨K,le⟩ := plus l e
  obtain ⟨y,ll⟩ := plus l l
  obtain ⟨z,ye⟩ := plus y e
  have hK := rc_succ hl le
  have hz := rc_succ (count_add w hl hl ll) ye
  obtain ⟨N,hN,far⟩ := op_cubic_far w two three four hK hH nH
  refine ⟨N,y,z,hN,ll,ye,?_⟩
  intro n c s p a b i j x u v read odd perfect big hp pn pp pa zi hj nn hx ub
  have hn := (count_read_counts w read.2).1
  have hb := count_mul w hp.1 (count_mul w hp.1 hp.1 pp) pa
  have nb := aq_live w pa hp.2.1 (aq_live w pp hp.2.1 hp.2.1)
  have hv := count_add w (count_mul w hH (count_add w hn hn nn) hx) hb ub
  have hj' := count_mul w hH (count_mul w hz hb zi) hj
  have zb := aq_comm w zi (cd_axis w hb)
  obtain ⟨B,hB,kb⟩ := cd_mul w hK hb
  rcases op_bound w hn hB with nx|bn
  · obtain ⟨U,Y,_,I,J,k,V,hU,_,ly,yu,_,_,ni,uj,_,_,ik,hk,vb⟩ :=
      far n c s p a b B read odd perfect big hp pn pp pa kb nx
    have eq := (an_group w).single ll ly
    have zu := op_many_succ w yu ((ag_rows w eq am_refl am_refl).mp ye)
    have iJ := op_within_mul w hb zu zb (aq_comm w uj (cd_axis w hb))
    obtain ⟨T,hT,ht⟩ := cd_mul w hH (count_mul w hU hb uj)
    have ui := am_move w hx am_refl ((an_group w).single nn ni) am_refl
    have sum := ag_distrib w ik ui hk ht
    have tv := (op_bound w hv hT).resolve_left fun vt =>
      read_no_back w vb ((op_shift w ub sum).mp vt)
    exact op_limit_strict w hj' hv (op_within_mul w hH iJ hj ht) tv
  obtain ⟨m,hm,_,bm⟩ := bn
  obtain ⟨L,_,bl⟩ := cd_mul w hb hl
  have bk := aq_comm w kb (cd_axis w hb)
  have lower := op_within_mul w hb ⟨e,count_one w,le⟩ bl bk
  have bx : Within Q e o B n := ⟨m,hm,bm⟩
  have ix := op_limit_add w (within_trans w lower bx) bx
    (ag_distrib w (az_rotate w ll le ye) bl bk zb) nn
  exact op_limit_strict w hj' hv (op_within_mul w hH ix hj hx) ⟨b,hb,nb,ub⟩

#print axioms op_cubic_uniform
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
