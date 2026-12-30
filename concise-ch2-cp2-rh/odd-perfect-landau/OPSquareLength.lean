import OPThirdSieve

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

/-- The same comparison works for any odd square with the two
    divisibilities in opposite directions between the scans. -/
theorem op_square_cycle (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (base : DivisorRead Q e o m l v) (va : CountDvd Q e o v a)
    (power : DivisorRead Q e o a c s) (ms : CountDvd Q e o m s)
    (odd : ¬ CountDvd Q e o d m) (hy : rc_count Q e o y) (yy : am_mul Q e o y y m)
    (kj : IntrinsicSum Q k e j) (jj : am_mul Q e o j j x) : CountDvd Q e o m x := by
  apply op_assemble_square w hy yy base.1 (rc_succ (rpow_count pow) kj) jj
  intro r h z b hr rm th ph hb rb _
  obtain ⟨u,W,V,i,_,hu,nu,ru,ei,_,_,_,Wj,Ve⟩ :=
    op_local_cycle w hp pow base va power ms kj hr rm th ph hb rb
  have no : ¬ CountDvd Q e o d r := fun dr => odd (cd_trans w dr rm)
  obtain ⟨q,pb⟩ := op_local_factor w hr ph hb ⟨r,hr.1,aq_comm w rb (cd_axis w hb)⟩
  exact op_return_order w two hr no pb hr.1 hr.2.1 (cd_self w hr.1) hu nu ru ei rb Wj Ve

/-- If each scan closes on the other and m is an odd square, every
    full prime power of m loses at most one copy in the length k+1.
    Hence the square of that length absorbs the whole of m. -/
theorem op_square_length (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (base : DivisorRead Q e o m l a)
    (power : DivisorRead Q e o a c s) (mm : IntrinsicSum Q m m s)
    (odd : ¬ CountDvd Q e o d m) (hy : rc_count Q e o y) (yy : am_mul Q e o y y m)
    (kj : IntrinsicSum Q k e j) (jj : am_mul Q e o j j x) : CountDvd Q e o m x := by
  apply op_assemble_square w hy yy base.1 (rc_succ (rpow_count pow) kj) jj
  intro r h z b hr rm th ph hb rb _
  obtain ⟨u,W,V,i,_,hu,nu,ru,ei,_,_,_,Wj,Ve⟩ :=
    op_local_return w hp pow base power mm kj hr rm th ph hb rb
  have no : ¬ CountDvd Q e o d r := fun dr => odd (cd_trans w dr rm)
  obtain ⟨q,pb⟩ := op_local_factor w hr ph hb ⟨r,hr.1,aq_comm w rb (cd_axis w hb)⟩
  exact op_return_order w two hr no pb hr.1 hr.2.1 (cd_self w hr.1) hu nu ru ei rb Wj Ve

/-- Each positive endpoint is a hit in its own scan. -/
theorem op_sum_bound (w : rw_marked Q e o f M D P)
    (read : DivisorRead Q e o a c s) : Within Q e o a s := by
  have ha := (count_read_counts w read.2).1
  obtain ⟨_,_,t,_,prev,_,hit⟩ := (count_read_cases read.2).resolve_left (fun start => read.1 start.1)
  rcases hit with ⟨_,_,ts⟩|⟨miss,_⟩
  · exact ⟨t,(count_read_counts w prev).2.2,an_swap w ts⟩
  exact (miss (cd_self w ha)).elim

/-- A prime in class one modulo four reaches the fifth count. -/
theorem op_turn_size (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e g)
    (hp : CountPrime Q e o p) (pe : CongruentCount Q e o l p e) : Within Q e o g p := by
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have el : Smaller Q e o e l := ⟨t,ht,roc_live w hd three,an_swap w four⟩
  obtain ⟨i,x,hi,li,xe⟩ := (count_class_quotient w hl (roc_live w ht four) (count_one w) el).mp pe
  have nx : ¬ SameRow Q x o := fun xo => hp.2.2.1 (am_rev ((rc_add_zero w xo).mp (an_swap w xe)))
  exact (op_shift w (an_swap w five) (an_swap w xe)).mpr (divisor_within w hl nx ⟨i,hi,li⟩)

#print axioms op_square_cycle
#print axioms op_square_length
#print axioms op_sum_bound
#print axioms op_turn_size
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
