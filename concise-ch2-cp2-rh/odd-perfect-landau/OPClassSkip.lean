import OPClassSides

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

/-- Write k = g+1. The smaller index i would put the product i·s
    between g and k. Use i² + u = (is)d + s for the lower bound,
    then i² + v = (is)d for the upper bound. -/
theorem op_class_skip (w : rw_marked Q e o f M D P)
    (hi : rc_count Q e o i) (ni : ¬ SameRow Q i o)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o)
    (sum : IntrinsicSum Q i j c) (sd : am_mul Q e o s d c)
    (ij : am_mul Q e o i j v) (vs : IntrinsicSum Q v s u)
    (hd : rc_count Q e o d) (de : IntrinsicSum Q d e r)
    (hg : rc_count Q e o g) (ge : IntrinsicSum Q g e k)
    (gr : am_mul Q e o g r y) (yu : Within Q e o y u)
    (kk : am_mul Q e o k k h) (kd : am_mul Q e o k d l)
    (uh : IntrinsicSum Q u h m) (ml : Within Q e o m l)
    (ik : Smaller Q e o i k) : False := by
  have plus := (an_group w).reversible.toProbeSum.total
  have hk := rc_succ hg ge
  have rd := cd_axis w hd
  have hr := rc_succ hd de
  have rr := cd_axis w hr
  obtain ⟨p,hp,is'⟩ := cd_mul w hi hs
  obtain ⟨q,_,ic⟩ := cd_mul w hi (count_mul w hs hd sd)
  have pd := am_compose w is' sd ic
  obtain ⟨a,ha,ii⟩ := cd_mul w hi hi
  have av := ag_distrib w sum ii ij ic
  have kp : Within Q e o k p := by
    have sp := divisor_within w hs (aq_live w is' ni ns) ⟨i,hi,aq_comm w is' (cd_axis w hs)⟩
    obtain ⟨b,au⟩ := plus a u
    have qs := bezout_translate w vs av au
    obtain ⟨x,_,pr⟩ := cd_mul w hp hr
    have qp := ag_distrib w de pd (am_one_right w (cd_axis w hp)) pr
    have bx := (op_shift w qs qp).mpr sp
    have ub : Smaller Q e o u b := ⟨a,ha,aq_live w ii ni ni,an_swap w au⟩
    obtain ⟨f',hf,nf,gf⟩ := (op_bound w hp hg).resolve_left (fun pg =>
      read_no_back w ub (within_trans w bx (within_trans w
        (op_within_mul w hr pg (aq_comm w pr rr) (aq_comm w gr rr)) yu)))
    obtain ⟨t,ht,te⟩ := (rc_cases hf).resolve_left nf
    exact ⟨t,ht,bezout_translate w (an_swap w te) ge gf⟩
  have lq := op_within_mul w hd kp (aq_comm w kd rd) (aq_comm w pd rd)
  obtain ⟨x,hx,_,ix⟩ := ik
  have le : Within Q e o i k := ⟨x,hx,ix⟩
  obtain ⟨z,_,ki⟩ := cd_mul w hk hi
  have ah := op_target_bound w hi le ii ki (op_within_mul w hk le ki kk)
  obtain ⟨b,vh⟩ := plus v h
  have qb := (op_shift w (an_swap w av) vh).mpr ah
  have mv := (op_shift w (an_swap w uh) (an_swap w vh)).mp
    (within_trans w ml (within_trans w lq qb))
  exact read_no_back w ⟨s,hs,ns,vs⟩ mv

#print axioms op_class_skip
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
