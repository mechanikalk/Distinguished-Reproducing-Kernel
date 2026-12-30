import OPAheadReflect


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


/-- Every positive even input with composite norm has a later
    even input sharing a prime no farther than twice the input. -/
theorem op_ahead_witness (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hy : rc_count Q e o y) (ny : ¬ SameRow Q y o) (ev : CountDvd Q e o d y)
    (yy : am_mul Q e o y y c) (ce : IntrinsicSum Q c e n)
    (dy : am_mul Q e o d y v) (no : ¬ CountPrime Q e o n) :
    ∃ x b z a, rc_count Q e o x ∧ CountDvd Q e o d x ∧ Smaller Q e o y x ∧ Within Q e o x v ∧
      am_mul Q e o x x b ∧ IntrinsicSum Q b e z ∧ CountPrime Q e o a ∧
      CountDvd Q e o a n ∧ CountDvd Q e o a z := by
  obtain ⟨q,p,hq,hp,_,yp,qp⟩ := op_ahead_split w hy ny yy ce no
  obtain ⟨h,hh,dh⟩ := id ev
  have nh : ¬ SameRow Q h o := fun ho => ny ((am_zero w dh).mpr (.inr ho))
  have one := count_one w
  have hd := rc_succ one two
  have ht := rc_succ hd three
  have qn : CountDvd Q e o q n := ⟨p,hp,qp⟩
  obtain ⟨j,hj,dq⟩ := cd_mul w hd hq.1
  rcases op_bound w hj hy with jy|yj
  · obtain ⟨x,yj'⟩ := (an_group w).reversible.toProbeSum.total y j
    have hx := count_add w hy hj yj'
    have lt : Smaller Q e o y x := ⟨j,hj,aq_live w dq (roc_live w one two) hq.2.1,yj'⟩
    have xv := (op_shift w yj' ((ri_double w two).mp dy)).mpr jy
    obtain ⟨b,_,xx⟩ := cd_mul w hx hx
    obtain ⟨z,be⟩ := (an_group w).reversible.toProbeSum.total b e
    have yx := residue_add_multiple w hy hq.1 hq.2.1 hd (aq_comm w dq (cd_axis w hq.1)) yj'
    have nz := residue_add_right w hq.1 hq.2.1 (residue_mul w hq.1 hq.2.1 yx yx yy xx) one ce be
    exact ⟨x,b,z,q,hx,cd_add w ev ⟨q,hq.1,dq⟩ yj',lt,xv,xx,be,hq,qn,residue_dvd_transport w hq.1 nz qn⟩
  obtain ⟨k,_,th⟩ := cd_mul w ht hh
  rcases op_ahead_compare w two three hh nh hy dh yy ce hq.1 hp qp dq th with jk|pk
  · obtain ⟨x,b,z,hx,dx,yx,xv,xx,be,qz⟩ :=
      op_ahead_reflect w two three hh hy dh yy ce dy hj yj th jk hq.1 hq.2.1
        ⟨d,hd,aq_comm w dq (cd_axis w hq.1)⟩ qn
    exact ⟨x,b,z,q,hx,dx,yx,xv,xx,be,hq,qn,qz⟩
  have np : ¬ SameRow Q p o := fun po => roc_live w (count_mul w hy hy yy) ce
    ((am_zero w qp).mpr (.inr po))
  have ne : ¬ SameRow Q p e := by
    intro eq
    have ye := divisor_within w one ny (show CountDvd Q e o e y from ⟨y,hy,am_one_left⟩)
    exact read_no_back w yp (within_trans w ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr eq⟩ ye)
  obtain ⟨a,ha,ap⟩ := count_prime_factor w hp np ne
  have an := cd_trans w ap ⟨q,hq.1,aq_comm w qp (cd_axis w hp)⟩
  obtain ⟨x,b,z,hx,dx,yx,xv,xx,be,az⟩ :=
    op_ahead_reflect w two three hh hy dh yy ce dy hp yp th pk ha.1 ha.2.1 ap an
  exact ⟨x,b,z,a,hx,dx,yx,xv,xx,be,ha,an,az⟩

#print axioms op_ahead_witness
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
