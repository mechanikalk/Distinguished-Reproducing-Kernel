import OPForkEven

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

/-- Every prime mark above a root below a nonunit modulus
    divides that modulus. Otherwise the modulus would divide
    the positive cofactor, which is at most the root. -/
theorem op_fork_mark (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (ne : ¬ SameRow Q m e) (hx : OPForkRoot Q e o m x)
    (px : CountPrime Q e o p) (qx : Smaller Q e o x p)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b)
    (pb : CountDvd Q e o p b) : CountDvd Q e o p m := by
  obtain ⟨a',b',xx',ae',mb'⟩ := hx.2.2
  have eq := am_congr w xx' xx am_refl am_refl
  have mb := cd_move w mb' am_refl ((an_group w).single ((ag_rows w eq am_refl am_refl).mp ae') ae)
  have nx : ¬ SameRow Q x o := by
    intro xo
    have ao := (am_zero w xx).mpr (.inl xo)
    have en := (rc_add_zero w ao).mp (an_swap w ae)
    obtain ⟨u,hu,mu⟩ := cd_move w mb am_refl (am_rev en)
    exact ne (factor_one w hm hu mu).1
  obtain ⟨q,hq,pq⟩ := pb
  have nq : ¬ SameRow Q q o := fun qo => roc_live w (count_mul w hx.1 hx.1 xx) ae
    ((am_zero w pq).mpr (.inr qo))
  have low := (op_large w hx.1 nx xx ae px qx hq pq).1
  refine (cd_decide w px.1 hm).resolve_right ?_
  intro miss
  have mq := op_peel w px hq pq hm miss mb
  exact read_no_back w hx.2.1 (within_trans w (divisor_within w hm nq mq) low)

/-- At most one even root below a nonunit modulus admits a
    prime mark above itself. The mark of the larger input
    divides both norms and lies above both inputs. -/
theorem op_fork_rare (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hm : rc_count Q e o m) (ne : ¬ SameRow Q m e)
    (hx : OPForkRoot Q e o m x) (hy : OPForkRoot Q e o m y)
    (dx : CountDvd Q e o d x) (dy : CountDvd Q e o d y)
    (px : CountPrime Q e o p) (qx : Smaller Q e o x p)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b) (pb : CountDvd Q e o p b)
    (pr : CountPrime Q e o r) (yr : Smaller Q e o y r)
    (yy : am_mul Q e o y y c) (ce : IntrinsicSum Q c e s) (rs : CountDvd Q e o r s) :
    SameRow Q x y := by
  rcases rc_distance w hx.1 hy.1 with ⟨g,hg,xg|yg⟩
  · have rm := op_fork_mark w hm ne hy pr yr yy ce rs
    have xr := op_limit_strict w hx.1 pr.1 ⟨g,hg,xg⟩ yr
    obtain ⟨a',b',xx',ae',mb⟩ := hx.2.2
    have odd : ¬ CountDvd Q e o d r := fun dr =>
      op_oct_successor w two (cd_trans w dy ⟨y,hy.1,yy⟩) ce (cd_trans w dr rs)
    obtain ⟨_,_,_,_,_,_,_,_,_,_,only⟩ := op_single_root w two pr odd ⟨y,c,s,hy.1,yy,ce,rs⟩
    exact am_trans (only x a' b' hx.1 dx xr xx' ae' (cd_trans w rm mb))
      (am_rev (only y c s hy.1 dy yr yy ce rs))
  have pm := op_fork_mark w hm ne hx px qx xx ae pb
  have yp := op_limit_strict w hy.1 px.1 ⟨g,hg,yg⟩ qx
  obtain ⟨c',s',yy',ce',ms⟩ := hy.2.2
  have odd : ¬ CountDvd Q e o d p := fun dp =>
    op_oct_successor w two (cd_trans w dx ⟨x,hx.1,xx⟩) ae (cd_trans w dp pb)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,only⟩ := op_single_root w two px odd ⟨x,a,b,hx.1,xx,ae,pb⟩
  exact am_trans (only x a b hx.1 dx qx xx ae pb)
    (am_rev (only y c' s' hy.1 dy yp yy' ce' (cd_trans w pm ms)))

#print axioms op_fork_mark
#print axioms op_fork_rare
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
